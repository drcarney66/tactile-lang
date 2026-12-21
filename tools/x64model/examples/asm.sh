#!/usr/bin/env bash
# Assemble an example and print its bytes and label offsets.
# Usage: examples/asm.sh name [as options]
set -euo pipefail
E=$(cd "$(dirname "$0")" && pwd)
O=${X64MODEL_OUT:-$E/../../../build/x64model}/examples
mkdir -p "$O"
as --64 "${@:2}" -o "$O/$1.o" "$E/$1.s"
objcopy -O binary -j .text "$O/$1.o" "$O/$1.bin"
printf 'bytes: ['
od -An -v -tu1 "$O/$1.bin" | tr -s ' \n' ' ' | sed 's/^ //; s/ $//; s/ /, /g'
echo ']'
nm -n "$O/$1.o"
objdump -d -M intel "$O/$1.o" | tail -n +8
