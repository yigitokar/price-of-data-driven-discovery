#!/bin/zsh
# builds main.pdf and ../guide/proof_guide.pdf (the guide needs main.aux); needs tectonic
cd "$(dirname "$0")" && for i in 1 2 3; do tectonic -k main.tex; done && (cd ../guide && tectonic proof_guide.tex); rm -f main.aux main.out
