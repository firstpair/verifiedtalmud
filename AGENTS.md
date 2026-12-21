# Working with Verified Talmud

## AnTT verification

Run both AnTT kernels in parallel whenever the machine can accommodate them. Build the cache once, freeze it read-only and start separate `antt-core --kernel new` and `antt-core --kernel proved` processes on that same cache. The pinned checker runs `--kernel both` sequentially. Increasing `-j` alone does not overlap the kernels.

Reserve at least two CPU workers per active pair and use the available cores across independent batches. Budget for both processes, concurrent elaboration and peak memory. Reduce simultaneous batches first if memory is tight. Use a serial fallback only when necessary and record why. Measure elapsed time before claiming a speedup.

Use identical proof limits, native extensions and axiom policy for both kernels. Require both to exit successfully, report the expected item count and zero omissions, and leave the cache unchanged. A missing, interrupted or failed kernel leaves the batch unverified.

In the [Verified Talmud runner](AnTT/check.py), pass `--parallel-kernels` explicitly for every theorem, context or full replay. For example, with the library in `/opt/antt`, run

```sh
python3 -B AnTT/check.py Talmud.Shema.onTime_mono --parallel-kernels
```

For a full replay, replace the theorem name with `--all`. Set `--jobs` to the number of batches that fit concurrently. The runner uses one worker per kernel, so two concurrent batches can occupy four kernel workers. See [AnTT/README.md](AnTT/README.md) for library paths and receipt checks.
