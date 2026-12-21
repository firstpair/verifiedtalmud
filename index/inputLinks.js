// Each key is an archived module and declaration line. Quoting changes
// both file lengths and line numbers. Never reuse an archive line by guess.
export const inputEdition = "readable-antt-1";
export const inputRepo = "firstpair/verifiedtalmud";
export const inputGuide =
  "https://github.com/" +
  inputRepo +
  "/blob/" +
  inputEdition +
  "/AnTT/reading/README.md";
export const readerDownload =
  "https://github.com/" +
  inputRepo +
  "/releases/download/" +
  inputEdition +
  "/verified-talmud-reader-1.html";

export function inputShard(path) {
  let value = 0;
  for (const c of path) value = (31 * value + c.codePointAt(0)) % 64;
  return value;
}

export function quotedLocation(map, path, line) {
  if (
    map?.edition !== inputEdition ||
    map.index !==
      "d1a378404ccae54492d16a33921fa081208a645a90cfc8b9bf43d12dfed4b5dd" ||
    map.inputs !==
      "7844635fd0dba74d8fd22255646db0ea262ea50b61dfed9415eae809c21a3aaa" ||
    !/^AnTT\/(sources|context)\/src\/[\w./'-]+\.antt$/.test(path) ||
    path.includes("..") ||
    !Number.isSafeInteger(line) ||
    line <= 0
  )
    return null;
  const start = map.files?.[path]?.[line];
  if (!Number.isSafeInteger(start) || start <= 0 || !Array.isArray(map.large))
    return null;
  const file = path.replace("AnTT/", "AnTT/reading/") + ".in";
  const large = map.large.includes(path);
  const host = large
    ? "https://raw.githubusercontent.com/" + inputRepo + "/"
    : "https://github.com/" + inputRepo + "/blob/";
  return {
    file,
    line: start,
    large,
    url: host + inputEdition + "/" + file + "#L" + start,
  };
}
