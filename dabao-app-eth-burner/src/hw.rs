//! One-way counters and the button, next to the keystore slots (`store`).
//!
//! * emulator: counters in a host file, and a button pressed over a local
//!   socket with `tools/press.py`;
//! * device: the keystore's one-way counters, and a button between PB4 and
//!   GND (header pins 34 and 33), polled every 10 ms.
use std::time::{Duration, Instant};

pub trait Counters {
    /// Value of one-way counter `i`, or `None` if it can't be read.
    fn read(&mut self, i: usize) -> Option<u32>;
    /// Add one to counter `i`; false if it didn't happen.
    fn increment(&mut self, i: usize) -> bool;
}

pub trait Button {
    /// Wait until `since + timeout` for a press held at least `hold` that
    /// started after `since`.
    fn wait_press(&mut self, since: Instant, hold: Duration, timeout: Duration) -> bool;
}

/// Device counters: `GetOneWayCounter` / `IncOneWayCounter` on the keystore
/// connection the slots use. Only `OneWayErr::None` is success; anything else
/// (out of bounds, a worn counter, a bad reply) is a failure.
#[cfg(target_os = "xous")]
pub struct KeystoreCounters(pub xous::CID);

#[cfg(target_os = "xous")]
impl KeystoreCounters {
    fn call(&self, op: keystore_api::Opcode, i: usize, magic: [usize; 3]) -> Option<usize> {
        let msg = xous::Message::new_blocking_scalar(op as usize, i, magic[0], magic[1], magic[2]);
        match xous::send_message(self.0, msg) {
            Ok(xous::Result::Scalar5(_, err, value, _, _)) if err == bao1x_api::OneWayErr::None as usize => Some(value),
            r => {
                log::error!("one-way counter {i}: {r:?}");
                None
            }
        }
    }
}

#[cfg(target_os = "xous")]
impl Counters for KeystoreCounters {
    fn read(&mut self, i: usize) -> Option<u32> {
        self.call(keystore_api::Opcode::GetOneWayCounter, i, keystore_api::OWC_MAGIC_GET).map(|v| v as u32)
    }

    fn increment(&mut self, i: usize) -> bool {
        self.call(keystore_api::Opcode::IncOneWayCounter, i, keystore_api::OWC_MAGIC_INC).is_some()
    }
}

/// Bootwait (OWC 80, on when odd) lets the host flash and start any
/// devkey-signed app without a press, and that app could read the seed. Turn
/// it off at boot; if it can't be confirmed off, stop here, so nothing is ever
/// signed with it on.
#[cfg(target_os = "xous")]
pub fn bootwait_off(counters: &mut KeystoreCounters) {
    use bao1x_api::OneWayEncoding;
    let owc = bao1x_api::BootWaitCoding::OFFSET;
    match counters.read(owc) {
        Some(v) if v % 2 == 0 => return log::info!("bootwait is off"),
        Some(_) => {}
        None => panic!("can't read bootwait"),
    }
    let off = xous::Message::new_blocking_scalar(keystore_api::Opcode::Bootwait as usize, 1, 0, 0, 0);
    let r = xous::send_message(counters.0, off);
    match counters.read(owc) {
        Some(v) if v % 2 == 0 => log::warn!("bootwait was on: turned it off ({r:?})"),
        v => panic!("bootwait is still on ({v:?}, {r:?})"),
    }
}

/// How long the raw level must hold before it counts as a change.
#[cfg(any(target_os = "xous", test))]
const DEBOUNCE: Duration = Duration::from_millis(50);

/// Turns raw button samples into presses, with the emulator button's rules:
/// the button must be seen released after the request arrived, a level counts
/// once stable for `DEBOUNCE`, and a press is timed from its press edge to its
/// release edge, which must come by `end`.
#[cfg(any(target_os = "xous", test))]
struct PressDetector {
    hold: Duration,
    end: Instant,
    raw: Option<(bool, Instant)>,
    stable: Option<bool>,
    armed: bool,
    down: Option<Instant>,
}

#[cfg(any(target_os = "xous", test))]
impl PressDetector {
    fn new(since: Instant, hold: Duration, timeout: Duration) -> Self {
        PressDetector { hold, end: since + timeout, raw: None, stable: None, armed: false, down: None }
    }

    /// Feed one sample (`pressed` at time `t`); true once a valid press ends.
    fn sample(&mut self, t: Instant, pressed: bool) -> bool {
        let edge = match self.raw {
            Some((level, at)) if level == pressed => at,
            _ => {
                self.raw = Some((pressed, t));
                t
            }
        };
        if t - edge < DEBOUNCE || self.stable == Some(pressed) {
            return false;
        }
        self.stable = Some(pressed);
        if pressed {
            self.down = self.armed.then_some(edge);
            return false;
        }
        self.armed = true;
        self.down.take().is_some_and(|d| edge - d >= self.hold && edge <= self.end)
    }
}

/// Device button: PB4 as an input with pull-up, pressed when low.
#[cfg(target_os = "xous")]
pub struct GpioButton(bao1x_api::IoxHal);

#[cfg(target_os = "xous")]
impl GpioButton {
    const PORT: bao1x_api::IoxPort = bao1x_api::IoxPort::PB;
    const PIN: u8 = 4;
    const POLL: Duration = Duration::from_millis(10);

    pub fn open() -> Self {
        use bao1x_api::{IoSetup, IoxDir, IoxEnable, IoxFunction};
        // `IoxHal::new` panics if the HAL isn't registered yet
        let xns = xous_names::XousNames::new().unwrap();
        xns.request_connection_blocking(bao1x_api::SERVER_NAME_BAO1X_HAL).expect("HAL");
        let hal = bao1x_api::IoxHal::new();
        hal.setup_pin(
            Self::PORT,
            Self::PIN,
            Some(IoxDir::Input),
            Some(IoxFunction::Gpio),
            Some(IoxEnable::Enable), // Schmitt trigger
            Some(IoxEnable::Enable), // pull-up
            None,
            None,
        );
        log::info!("button: PB4 to GND");
        GpioButton(hal)
    }
}

#[cfg(target_os = "xous")]
impl Button for GpioButton {
    fn wait_press(&mut self, since: Instant, hold: Duration, timeout: Duration) -> bool {
        let mut p = PressDetector::new(since, hold, timeout);
        // a release edge just before the end is confirmed one debounce later
        while Instant::now() < since + timeout + DEBOUNCE {
            let pressed = self.0.get_gpio_pin_value(Self::PORT, Self::PIN) == bao1x_api::IoxValue::Low;
            if p.sample(Instant::now(), pressed) {
                return true;
            }
            std::thread::sleep(Self::POLL);
        }
        false
    }
}

/// Emulator counters: 256 little-endian `u32` in `ETH_BURNER_COUNTERS` or
/// `target/eth-burner-counters.bin`. They only go up.
#[cfg(not(target_os = "xous"))]
pub struct FileCounters(std::path::PathBuf);

#[cfg(not(target_os = "xous"))]
impl FileCounters {
    pub fn open() -> Self {
        let path = std::env::var_os("ETH_BURNER_COUNTERS")
            .map(std::path::PathBuf::from)
            .unwrap_or_else(|| std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("target/eth-burner-counters.bin"));
        log::info!("emulated one-way counters: {path:?}");
        FileCounters(path)
    }

    fn all(&self) -> Vec<u8> {
        std::fs::read(&self.0).ok().filter(|d| d.len() == 1024).unwrap_or_else(|| vec![0; 1024])
    }
}

#[cfg(not(target_os = "xous"))]
impl Counters for FileCounters {
    fn read(&mut self, i: usize) -> Option<u32> {
        let d = self.all();
        Some(u32::from_le_bytes(d.get(4 * i..4 * i + 4)?.try_into().ok()?))
    }

    fn increment(&mut self, i: usize) -> bool {
        let mut d = self.all();
        let Some(Some(v)) = self.read(i).map(|v| v.checked_add(1)) else { return false };
        d[4 * i..4 * i + 4].copy_from_slice(&v.to_le_bytes());
        std::fs::write(&self.0, d).is_ok()
    }
}

/// Emulator button: `tools/press.py` connects to 127.0.0.1 port
/// `ETH_BURNER_BUTTON_PORT` (default 7601) and sends `down`, then `up` once
/// it has held the button, one per line.
#[cfg(not(target_os = "xous"))]
pub struct SocketButton(std::sync::mpsc::Receiver<(Instant, Duration)>);

#[cfg(not(target_os = "xous"))]
impl SocketButton {
    pub fn open() -> Self {
        use std::io::BufRead;
        let port: u16 = std::env::var("ETH_BURNER_BUTTON_PORT").ok().and_then(|p| p.parse().ok()).unwrap_or(7601);
        let listener = std::net::TcpListener::bind(("127.0.0.1", port)).expect("can't bind the button socket");
        log::info!("emulated button: 127.0.0.1:{port}");
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                let mut down = None;
                for line in std::io::BufReader::new(stream).lines().map_while(Result::ok) {
                    match (line.trim(), down) {
                        ("down", _) => down = Some(Instant::now()),
                        ("up", Some(t)) => {
                            tx.send((t, t.elapsed())).ok();
                            down = None;
                        }
                        _ => {}
                    }
                }
            }
        });
        SocketButton(rx)
    }
}

#[cfg(not(target_os = "xous"))]
impl Button for SocketButton {
    fn wait_press(&mut self, since: Instant, hold: Duration, timeout: Duration) -> bool {
        let end = since + timeout;
        loop {
            let left = end.saturating_duration_since(Instant::now());
            match self.0.recv_timeout(left) {
                // a press already under way when the request arrived doesn't count
                Ok((start, held)) if start >= since && held >= hold => return true,
                Ok(_) => continue,
                Err(_) => return false,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Feed `(ms, pressed)` samples every 10 ms; returns the time (ms) the
    /// detector reports a press, if it does.
    fn run(since: Instant, hold_ms: u64, levels: &[(u64, bool)]) -> Option<u64> {
        let mut p = PressDetector::new(since, Duration::from_millis(hold_ms), Duration::from_millis(1000));
        let level = |t| levels.iter().rev().find(|&&(from, _)| from <= t).unwrap().1;
        (0..1200).step_by(10).find(|&t| p.sample(since + Duration::from_millis(t), level(t)))
    }

    #[test]
    fn a_press_must_start_released_be_held_and_end_in_time() {
        let t0 = Instant::now();
        // held when the request arrives, released, then a 200 ms press: only the second counts
        assert_eq!(run(t0, 100, &[(0, true), (100, false), (300, true), (500, false)]), Some(550));
        // held when the request arrives and released: nothing
        assert_eq!(run(t0, 100, &[(0, true), (300, false)]), None);
        // a 30 ms bounce is ignored, and an 80 ms press is too short for a 100 ms hold
        assert_eq!(run(t0, 100, &[(0, false), (200, true), (230, false), (400, true), (480, false)]), None);
        // a press released after the timeout doesn't count
        assert_eq!(run(t0, 100, &[(0, false), (900, true), (1050, false)]), None);
    }
}
