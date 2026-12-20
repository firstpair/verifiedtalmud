# Name and paragraph index

[Download the standalone browser](https://github.com/firstpair/verifiedtalmud/releases/download/v1.0.0/verified-talmud-1.0.0-index.html) or get the [complete release files](https://github.com/firstpair/verifiedtalmud/releases/tag/v1.0.0). The file `reader.html` in this directory is the source template. The release download contains the data.

## Finding a result

* In **Names**, look for an English or Hebrew spelling, an alias or a catalog key. Vowel points and capitalization are optional. If a spelling matches only an alias, the list shows that alias below the heading. Select **In theorem types** to show only names that occur in a theorem type. On a profile, **In Lean** lists the results that use that name directly. **Editorial only** finds additional associations made by an editor. **Sections** lists possible reading locations.
* In **Passages**, try `Shabbat 56b:19`, `JT Terumot 8:3:29` or `ירושלמי תרומות 8:3:29`. You can paste a Sefaria passage link here. A whole section lists candidate names. A single paragraph lists results citing it, with the narrowest citations first. A registered range such as `Sotah 31a:20–31b:2` opens the results that cite that exact range, with a link to each paragraph it contains.
* In **Proofs**, search by title, theorem name or citation. Open a result to read the editorial note, Lean type and source excerpt. Follow **Results in this file** for the other results proved alongside it. The full Lean file includes the definitions and assumptions behind them.

**Words in this theorem** shows Hebrew or Aramaic lists the theorem equates to a slice of a longer list. A caption such as **Words 58–66** links to the paragraph when the slice comes from an indexed word list in the same Lean file. A slice of a combined or edited list can appear without a caption. To see all the indexed excerpts, including context used elsewhere in the file, open **Word lists in this Lean file**.

The downloaded HTML runs locally in a modern browser with JavaScript and gzip decompression. The index and proof excerpts work offline. Links marked ↗ open external sites.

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
register=verified-talmud-1.0.0-statements.json.gz
python3 scripts/paragraphs.py --register "$register" --check --json
python3 scripts/test_paragraphs.py
python3 scripts/test_indexes.py
python3 scripts/test_quotations.py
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

### Rebuilding the browser and database

Both builders check the full register against this checkout and the report before writing their output. Pass an unused filename for each output. HTML source links use the requested tag or commit ID.

```sh
python3 scripts/reader.py "$register" local.html --revision v1.0.0
python3 scripts/database.py "$register" local.sqlite
```

### Querying the SQLite download

Uncompress the database with `gzip -dk verified-talmud-1.0.0.sqlite.gz`, then open `verified-talmud-1.0.0.sqlite` in SQLite. All content is local. The two views let you go from a spelling or a paragraph number to a theorem.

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

The `person`, `alias` and `location` tables contain the directory. The `attribution` table has one row per theorem and slug, with `direct = 1` for a name used in its type and `direct = 0` for an editorial association only. The `citation` table records the exact source label, external URL and span size. The `cites` table connects a numbered citation to every paragraph it contains. The [schema](../scripts/database.py) includes foreign keys. The build checks relational integrity and compares database counts with the coverage report.
