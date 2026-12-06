#!/usr/bin/env python3
"""Press the emulator's button: `press.py` (a short press) or `press.py --long` (3.5 s).

ETH_BURNER_BUTTON_PORT changes the port (default 7601)."""
import os, socket, sys, time

def press(seconds=0.1, port=None):
    port = port or int(os.environ.get("ETH_BURNER_BUTTON_PORT", 7601))
    with socket.create_connection(("127.0.0.1", port)) as s:
        s.sendall(b"down\n")
        time.sleep(seconds)
        s.sendall(b"up\n")

if __name__ == "__main__":
    press(3.5 if "--long" in sys.argv else 0.1)
