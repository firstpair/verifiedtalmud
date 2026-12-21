# Name and paragraph index

[Download the offline reader](https://github.com/firstpair/verifiedtalmud/releases/download/readable-antt-1/verified-talmud-reader-1.html) to see the Hebrew quotations, lists and operators beside the Lean declarations. Select **Source** in the AnTT panel for the archived text. The copy button copies that exact declaration. For an editable input or runnable batch, see [Reading AnTT](../AnTT/reading/README.md).

The reader uses the same statement data as [the original index](https://github.com/firstpair/verifiedtalmud/releases/download/v1.1.0/verified-talmud-1.1.0-index.html) in the [1.1 release](https://github.com/firstpair/verifiedtalmud/releases/tag/v1.1.0). The local files `reader.html`, `anttReading.js` and `inputLinks.js` supply the template, reading notation and links to editable inputs. The download embeds the scripts, the line map and all proof data. You can compare the proofs offline. Opening a linked repository file requires a connection.

Follow **Quoted input** to open an editable declaration. **Quoted words** opens the list behind a cited passage. The line links in the archived source still point to the original checked text.

## Finding a result

* In **Names**, look for an English or Hebrew spelling, an alias or a catalog key. Vowel points and capitalization are optional. If a spelling matches only an alias, the list shows that alias below the heading. Select **In theorem types** to show only names that occur in a theorem type. On a profile, **In Lean** lists the results that use that name directly. **Editorial only** finds additional associations made by an editor. **Sections** lists possible reading locations.
* In **Passages**, try `Shabbat 56b:19`, `JT Terumot 8:3:29` or `ירושלמי תרומות 8:3:29`. You can paste a Sefaria passage link here. A whole section lists candidate names. A single paragraph lists results citing it, with the narrowest citations first. A registered range such as `Sotah 31a:20–31b:2` opens the results that cite that exact range, with a link to each paragraph it contains.
* In **Proofs**, search by title, theorem name or citation. Open a result to read the editorial note and Lean type. Select **Lean**, **AnTT** or **Compare** to see the full declarations. Use **Jump to proof** to move through long AnTT signatures. The translation includes its batch, item count, axioms and a replay link. Follow **Results in this file** for the other results proved alongside it. The full Lean file includes the definitions and assumptions behind them.

**Words in this theorem** shows a Hebrew or Aramaic phrase when the statement equates a slice of a list to those literal words. Follow the numbered caption to the passage or **AnTT words** to the corresponding list definition. [The resolver](../scripts/phrases.py) follows aliases, concatenations and slices, then compares the words to the decoded AnTT definition at the computed position. It located 86,077 occurrences in 62,876 theorem types. One runs across two folio sides, [Bava Kamma 32a to 32b](https://talmud.name/#proof/Talmud.GreetingTheBrideAtTwilight.textualCase?view=both). We leave out a list of [normalized kinship labels](../VerifiedTalmud/FifteenRelationshipsAcrossTwoPages.lean) that drops conjunctions. Open **Word lists in this Lean file** to see all indexed excerpts in the file, including context used elsewhere.

The downloaded HTML runs locally in a modern browser with JavaScript and gzip decompression. The index and both sets of proofs work offline. Links marked ↗ open external sites.

## What a name means

[names.json](names.json) is a UTF-8 array of profiles. The stable `id` is the slug stored in `Talmud.Person`. The two catalog modules define one value per slug. Separate headings can identify different readings, two positions in a list, groups, speakers with the same name or later commentators. The 3,300 entries do not imply 3,300 distinct historical people.

| Field | Meaning |
| --- | --- |
| `en`, `he`, `aliases` | English heading, Hebrew heading when known and additional forms for lookup |
| `era`, `group` | Editorial categories for browsing |
| `locations` | Tractate title to a list of folio sides or chapter and halakhah labels, in reading order |
| `identityNote` | Optional note on a spelling, attribution or identification |
| `passage`, `work` | Optional Sefaria reference for a reading or a related work |
| `collective`, `supplied` | Optional group name and reference where an individual name is supplied |

The directory combines [Sefaria Topics](https://www.sefaria.org/topics) with editorial additions, alias comparisons and review against the source texts. There are 95,892 section links under 3,235 headings. Forms that occur in a patronymic or as an ordinary word can be misleading. Some headings have no assigned location. For example, the sections that give only the name Rav Kahana do not say which numbered catalog entry to use.

The same name may be evidence for two readings. In [Jerusalem Talmud Yevamot 16:5:5](../statements/CaravanIdentity.json), a question reverses Yoḥanan and Yonatan. The answer restores their order. The two headings let you locate both readings of the testimony about one man. An ordinary word can also resemble a name. The index treats the opening of a blessing differently from the name Barukh, and separates mentions of Rabbi Yonah from the prophet and the word for a dove. Some cases remain uncertain.

A reader can search for the initials in the original text. At [Berakhot 11a:23](https://www.sefaria.org/Berakhot.11a.23), ר״ט stands for Rabbi Tarfon. At [Nedarim 62b:8](https://www.sefaria.org/Nedarim.62b.8) the initials רשב״ג expand to Rabban Shimon ben Gamliel. Searching the initials brings up both catalog entries. The abbreviation alone cannot tell us which generation is meant.

The register has two fields for people. `people` contains all editorial associations for the result, including every `direct` name. The Lean exporter inspects the constants in the theorem type for the direct field. A value used only inside a definition or a proof term does not qualify. Two constants can have the same slug. Count distinct slugs per theorem when building an index.

## Sources and citation rules

[corpus.json](corpus.json) records the exact section boundaries used for the [coverage report](summary.json). Each tractate has a title, Hebrew title, tradition, source metadata and a `sections` map. Its values are counts of original, one-based paragraphs. The text arrays come from the December 1, 2026 [Sefaria export](https://github.com/Sefaria/Sefaria-Export).

* The Bavli follows **Wikisource Talmud Bavli** from [Hebrew Wikisource](https://he.wikisource.org/wiki/תלמוד_בבלי). The export lists CC BY-SA.
* The Yerushalmi follows **The Jerusalem Talmud, edition by Heinrich W. Guggenheimer**, Berlin, De Gruyter, 1999–2015. The export lists CC BY.
* Six sections in Jerusalem Talmud Niddah, 4:2 through 4:7, use the **Venice Edition**. Its export lists the license as unknown. Only the sections in the supplement’s `include` list count.

Other editions can divide the text differently. The denominator comes from the Hebrew and Aramaic source arrays. The distribution contains an index and selected proof material. It does not bundle the full English reading editions.

Each source’s `path` is relative to the Sefaria export root. Its `generation` identifies the file in Sefaria’s public Google Cloud Storage bucket. The `textSha256` digest covers the complete `text` array, including empty sections outside the counted text. It uses the UTF-8 bytes of `json.dumps(text, ensure_ascii=False, separators=(",", ":"))`. Later changes to a witness will produce a mismatch.

For example, `Sotah 31a:20–31b:2` includes paragraph 20 through the end of 31a, then 1 and 2 on 31b. Each paragraph gets credit once. A citation to `Shabbat 21b` without a number gives no paragraph credit. References beginning with `Mishnah` belong to the separate Mishnah count. A citation establishes the intended textual scope of a result. It does not certify a translation or exhaust the discussion.

## Recounting from the sources

Use Python 3.10 or later at the repository root. The following command works offline. It reads every statement dossier, checks catalog keys and location references, expands each numbered citation, fails on any uncovered paragraph and compares the counts to the report.

```sh
python3 scripts/paragraphs.py --check
```

To check the denominator against the original texts, point `--sources` at a local Sefaria export. If you need a copy, the first command below retrieves just the 77 source files used here, about 31 MB. You can rerun it after an interruption. It checks existing files and leaves them in place.

```sh
python3 scripts/fetch_sources.py ../talmud-sources
python3 scripts/paragraphs.py --sources ../talmud-sources --check
```

The downloader requests each recorded generation. If the server no longer has that version, it tries the current file at the same path. It accepts a file only when the edition, license and text digest match. If a source has changed, you will need an earlier copy to repeat the text check. The offline count still works from the section lengths in `corpus.json`.

For the additional name and proof checks, download the register from the same release or [rebuild it with Lean](../README.md#building). A fresh export from Lean performs the kernel type and axiom audit. The Python check on a downloaded register compares every editorial field and proof excerpt with the checkout. It reads the direct links from that export.

```sh
register=verified-talmud-1.1.0-statements.json.gz
python3 scripts/paragraphs.py --register "$register" --check --json
python3 scripts/test_paragraphs.py
python3 scripts/test_indexes.py
python3 scripts/test_quotations.py
python3 scripts/test_translated_words.py
python3 scripts/test_phrases.py
```

The complete set of release downloads includes `SHA256SUMS`. Run `shasum -a 256 -c SHA256SUMS` in the directory with all the listed files to check them. The compressed register is the UTF-8 JSON array from [export.py](../scripts/export.py). Each row carries the fields in the [statement guide](../EXTENDING.md), plus `direct`, `type`, `proof`, `module` and the one-based starting `line`.

### Checking the words in Lean

[quotations.json](quotations.json) records 66,391 Hebrew and Aramaic word lists in 33,049 Lean files. They draw on 61,421 different paragraphs. These counts describe excerpts. They are independent of the 94,045 paragraphs reached by citations.

Each row gives the Lean declaration, tractate, section, one-based paragraph, first token offset and stopping offset. Offsets start at zero and exclude the stopping offset. For example, the first row locates `Talmud.AcquiredFieldDeed.unconditional` at Bava Batra 150b:12 with offsets 11 and 19. The offline browser calls these **Words 12–19**. On a proof page, open **Word lists in this Lean file** to see the references. On a paragraph page, open **Word lists from this paragraph** to find the files.

The checker strips HTML markup and note text, treats line breaks as spaces and splits on whitespace. It preserves punctuation, vowel points and spelling. It compares the resulting slice word for word with the list evaluated by Lean. A file may include background for several results. The index does not establish that every proof in that file uses every list.

With a local copy of the sources, the first command checks text digests and offsets without Lean. The next two require a completed `lake build`. Try one file before evaluating all the lists.

```sh
python3 scripts/quotations.py ../talmud-sources --positions-only
python3 scripts/quotations.py ../talmud-sources --module TheTwoYohanansAtBetSherai
python3 scripts/quotations.py ../talmud-sources
```

### Checking the words in AnTT

[antt-words.json](antt-words.json) maps each Lean list name to a local AnTT symbol and its one-based line. Look under `AnTT/sources/src/VerifiedTalmud` for that module, or under `AnTT/context/src/VerifiedTalmud` for the [65 additional checks](../AnTT/context/README.md). The module matters because short translated names can recur.

The first command checks the AnTT strings against the pinned texts after checking their file hashes. The second checks both Lean and AnTT against the same texts and requires a Lean build. The third locates verbatim phrases in the released types. It works without Lean.

```sh
python3 scripts/translated_words.py ../talmud-sources --without-lean
python3 scripts/translated_words.py ../talmud-sources
python3 scripts/phrases.py "$register"
```

The [decoder](../scripts/translated_words.py) accepts only the character, string, list and local binding forms used for literal data. An unknown encoding stops the comparison. [Kernel replay](../AnTT/README.md) is a separate operation.

### Rebuilding the browser and database

Both builders check the full register against this checkout and the report before writing their output. Pass an unused filename for each output. HTML source links use the requested tag or commit ID.

```sh
python3 scripts/reader.py "$register" local.html --revision v1.1.0
python3 scripts/database.py "$register" local.sqlite
```

### Querying the SQLite download

Uncompress the database with `gzip -dk verified-talmud-1.1.0.sqlite.gz`, then open `verified-talmud-1.1.0.sqlite` in SQLite. All content is local. The two views let you go from a spelling or a paragraph number to a theorem.

```sql
SELECT english, hebrew, source, name
FROM by_name
WHERE slug = 'rabbi-yohanan-b-nuri' AND direct = 1
ORDER BY source, name;

SELECT source, paragraph_count, name, title
FROM by_paragraph
WHERE book = 'Jerusalem Talmud Terumot' AND section = '8:3' AND number = 29
ORDER BY paragraph_count, name;

SELECT statement, proof, module, line
FROM theorem
WHERE name = 'Talmud.TheTwoYohanansAtBetSherai.fatherAndVisitor';

SELECT COUNT(*) AS uncited
FROM paragraph AS p
WHERE NOT EXISTS (SELECT 1 FROM cites WHERE paragraph_id = p.id);
```

A spelling can lead to more than one person. For example, this query returns one heading for Jonathan’s son and one for Saul and Rizpah’s son. Both are called Mephibosheth in [Jerusalem Talmud Kiddushin 4:1:8](https://www.sefaria.org/Jerusalem_Talmud_Kiddushin.4.1.8).

```sql
SELECT DISTINCT p.slug, p.english, p.hebrew
FROM person AS p LEFT JOIN alias AS a ON a.slug = p.slug
WHERE 'Mephibosheth' IN (p.english, p.hebrew, a.spelling)
ORDER BY p.slug;
```

To see how closely the results address individual paragraphs, group each paragraph by the length of the shortest citation containing it. The first three rows count 28,791 paragraphs with a citation of their own, 34,083 whose shortest citation covers two paragraphs, and 18,084 whose shortest citation covers three. For 331 paragraphs, even the shortest citation covers more than ten. These are useful places to look for questions that deserve a separate proof.

```sql
WITH shortest AS (
  SELECT s.paragraph_id, MIN(c.paragraph_count) AS span
  FROM cites AS s JOIN citation AS c ON s.citation_id = c.id
  GROUP BY s.paragraph_id
)
SELECT span, COUNT(*) AS paragraphs
FROM shortest GROUP BY span ORDER BY span;
```

The `quotation` table records the word positions. The list for the visit at Bet Sherai starts at offset 0 and stops at 101. The following query converts the starting offset to a one-based word number.

```sql
SELECT q.declaration, p.book, p.section, p.number,
       q.start_token + 1 AS first_word, q.stop_token AS last_word
FROM quotation AS q JOIN paragraph AS p ON p.id = q.paragraph_id
WHERE q.module = 'VerifiedTalmud.TheTwoYohanansAtBetSherai';
```

In SQLite schema version 2, each `theorem` has one `antt` row. The latter stores the source path, one-based declaration and equation lines, local symbol, batch, number of items per kernel in that batch, reported axioms as a JSON array and the complete translated declaration. The computation repeats dependencies in many batches, so adding the item counts would overstate the size of the library.

```sql
SELECT t.name, t.proof AS lean, a.proof AS antt, a.axioms
FROM theorem AS t JOIN antt AS a ON a.theorem_id = t.id
WHERE t.name = 'Talmud.David.royal_offset';
```

Each `phrase` holds the literal text of a matching clause. Its `phrase_part` rows point into `quotation` in order. This query returns two rows for one phrase. An offset is zero-based with an exclusive end, so add one only to the start to display word numbers.

```sql
SELECT f.text, p.book, p.section, p.number, x.start_token + 1 AS first_word,
       x.stop_token AS last_word, q.antt_file, q.antt_line
FROM theorem AS t
JOIN phrase AS f ON f.theorem_id = t.id
JOIN phrase_part AS x USING (theorem_id, ordinal)
JOIN quotation AS q USING (declaration)
JOIN paragraph AS p ON p.id = q.paragraph_id
WHERE t.name = 'Talmud.GreetingTheBrideAtTwilight.textualCase'
  AND f.text = 'חנינא בואו ונצא'
ORDER BY x.part;
```

The `person`, `alias` and `location` tables contain the directory. The `attribution` table has one row per theorem and slug, with `direct = 1` for a name used in its type and `direct = 0` for an editorial association only. The `citation` table records the exact source label, external URL and span size. The `cites` table connects a numbered citation to every paragraph it contains. The [schema](../scripts/database.py) includes foreign keys. The build checks relational integrity and compares database counts with the coverage report.

### Comparing Yoḥanan and Yonatan

Choose **Readings** in the offline index or [compare all 18 occurrences online](https://talmud.name/#readings). The pointed Hebrew edition, the Venice edition and the archived English each supply a token for each occurrence. The [name readings](name-readings.json) preserve the spelling, punctuation and zero-based offsets in those three witnesses. The occurrence number starts at one and counts only the two names. The displayed reading follows the pointed text. These are name labels. The sample contains suspected discrepancies and three controls, so its proportions say nothing about the error rate elsewhere.

The [two identical English forms](../VerifiedTalmud/NameWitnesses.lean) in Jerusalem Talmud Ketubot 10:3:2 have the same paragraph address and different Hebrew readings. [The occurrence key](../VerifiedTalmud/OccurrenceLookup.lean) recovers both readings. The following query returns the one place in the sample where the Hebrew witnesses disagree.

```sql
SELECT p.book, p.section, p.number, r.occurrence, r.pointed, r.venice, r.english
FROM name_reading AS r JOIN paragraph AS p ON r.paragraph_id = p.id
WHERE r.pointed_name <> r.venice_name;
```

The [comparison script](../scripts/readings.py) checks the 18 rows in Lean against the actual AnTT records used in both batches, including a compressed variant. It needs zstd. A completed Lean build lets you also check the compiled name lookup and seven short English lists. These extra comparisons are separate from the 66,391 original-language lists.

```sh
python3 scripts/readings.py
python3 scripts/readings.py --query > readings.lean
lake env lean readings.lean > readings.out
python3 scripts/readings.py --compiled readings.out
```
