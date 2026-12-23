"""How much more memory a process takes when it does the same thing again and again."""

import subprocess
import sys

_PROGRAM = """
import resource
{prepare}
def run(times):
    for number in range(times):
        {step}
run({few})
before = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
run({many})
print(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / before - 1)
"""


def growth(prepare: str, step: str, few: int, many: int) -> float:
    """The share by which the most memory taken grew when ``step`` ran ``many`` times more after the first ``few``.

    A fresh process does it: in one that has done other things, memory freed before hides what is kept. ``step`` is
    one statement and may use ``number``, which counts the times.
    """
    program = _PROGRAM.format(prepare=prepare, step=step, few=few, many=many)
    return float(subprocess.run([sys.executable, "-c", program], check=True, capture_output=True, text=True).stdout)
