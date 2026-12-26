#!/usr/bin/env bash
# Independent C++ enumeration. No Lean dependencies.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -f "$tmp/check" "$tmp/actual.txt"; rmdir "$tmp"' EXIT
"${CXX:-c++}" -std=c++17 -O3 -ftrapv -Wall -Wextra checks/check.cpp -o "$tmp/check"
"$tmp/check" | tee "$tmp/actual.txt"
diff -u checks/expected.txt "$tmp/actual.txt"
echo 'PASS · independent search'
