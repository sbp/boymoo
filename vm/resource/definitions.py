"""Collect ACL2 definitions from statement books, to compile and run them."""

from pathlib import Path
import re


def definitions(books, program):
    """Yield the definitions of the books that the text of the program calls, in order.

    Theorem events are left out."""
    yield '(in-package "ACL2")\n(program)'
    events = {}
    for name in books:
        text = Path(f"vm/{name}.statements").read_text()
        for event in re.split(r"\n(?=\(def|;)", text):
            if event.startswith("(defun "):
                events[event.split()[1]] = event.rstrip()

    def calls(body):
        return set(re.findall(r"\(([A-Z0-9-]+)", body.upper())) & events.keys()

    needed = set()
    todo = calls(program)
    while todo:
        key = todo.pop()
        needed.add(key)
        todo.update(calls(events[key]) - needed)
    for key in events:
        if key in needed:
            yield events[key]
