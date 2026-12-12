#!/bin/sh
set -eu
cd "$(dirname "$0")"/..
lake build Fuglede.Complete Fuglede.Case210Complete Fuglede.GramAll Fuglede.CubicMain
for route in ByAxes ByGram ByThird ByPowers
do
  lake env lean "Routes/$route.lean"
done
python3 Routes/check_imports.py
