"""Run the finite extraction checks and the separate geometry certificate."""
import subprocess
import sys
from pathlib import Path

if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    for name in ("verify_rate", "four_maps", "two_rounds", "interpolation",
                 "pure_composition", "verify_zero_corner"):
        print(f"\n[{name}.py]", flush=True)
        subprocess.run([sys.executable, "-I", str(root / (name + ".py"))], check=True)
    print("\nAll checks passed.")
