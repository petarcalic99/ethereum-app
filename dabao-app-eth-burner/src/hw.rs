//! One-way counters and the button, next to the keystore slots (`store`).
//!
//! * emulator: counters in a host file, and a button pressed over a local
//!   socket with `tools/press.py`;
//! * device: not wired yet; both fail closed (nothing is charged, no press
//!   ever arrives), so the device signs nothing until they are.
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

#[cfg(target_os = "xous")]
pub struct Unwired;

#[cfg(target_os = "xous")]
impl Counters for Unwired {
    fn read(&mut self, _: usize) -> Option<u32> {
        None
    }
    fn increment(&mut self, _: usize) -> bool {
        false
    }
}

#[cfg(target_os = "xous")]
impl Button for Unwired {
    fn wait_press(&mut self, _: Instant, _: Duration, _: Duration) -> bool {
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
