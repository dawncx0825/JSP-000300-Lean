export LEAN_NUM_THREADS=2
export LEAN_PATH="$PWD/build"
mkdir -p build/JSP300
for lib in "${CACHE_ROOT:-.lake/packages}"/*/.lake/build/lib/lean; do
  if [ -d "$lib" ]; then export LEAN_PATH="$LEAN_PATH:$lib"; fi
done
export LEAN_PATH="$LEAN_PATH:$(lean --print-prefix)/lib/lean"
