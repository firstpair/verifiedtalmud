# A passage at a time

The unit of work is a cited dispute or inference. Start with the Mishnah, link parallel discussions in the two Talmuds separately, and record differences in witnesses. Prioritize reusable structures such as time windows, testimony, obligations and division. Keep narrative and nonformal material in the citation index until there is a specific proposition to test.

1. Record the precise source, speaker, alternatives and omissions. Label assumptions SOURCE, DISPUTE or MODELING. A second reader should check the transcription and interpretation independently.
2. Write one independent Lean module per passage under VerifiedTalmud.lean's library. Parameterize disagreements. Separate the domain rules from named attributions. Use Talmud.Person values with stable name-index slugs for participants. A name can identify a subject, an authority or a disputant.
3. Prove at least one general implication and check a boundary case or counterexample. No placeholders or new axioms. Prefer small finite cases, omega and decidable propositions. Avoid reasoning by enumerating instances when a universal invariant is available.
4. Register public results in a JSON array in statements/Module.json. Each row has string fields theorem (fully qualified), title (plain English), source (e.g. Mishnah Berakhot 1:1), url (Sefaria), note (scope) and people (array of exact slugs). These are editorial links, separate from the proof. Rebuild the import root and check every exported declaration, its type and axiom dependencies before publication.
5. Work on disjoint modules in parallel. Cache compiled imports and rerun only affected builds. Audit for vacuous models, conflated speakers and unsupported cross-text equivalence. Track source review separately from compilation. Count only checked declarations as formal results. Keep questions of authorship, history and normative rulings outside that count.

## Checking names

The export reads Person constants in the kernel type to produce the direct field. A name occurring only in a definition body, proof term or editorial note is outside that field. Every direct slug must also appear in people. For example, keep an authority visible in a theorem about a reported position by passing the catalog value to a parameterized relation. Use a generic theorem when the inference itself is independent of the speaker. Avoid assigning the anonymous half of a dispute by guesswork.

For a new name, add the same stable slug to the Lean catalog and [bilingual directory](index/names.json). If a passage leaves the identity open, record that uncertainty. An alias can preserve a variant spelling. Use a separate heading when collapsing the readings would erase the question.

## Checking a contribution

Build a single module with `lake build VerifiedTalmud.Morning` or the corresponding module name. Import the finished module in `VerifiedTalmud.lean`. Keep standalone Mishnah citations distinct from the two Talmuds. Give the paragraph numbers of the passages your result addresses. For a range, include both endpoints.

If the file defines a list of original-language words, record the exact source and offsets in [quotations.json](index/quotations.json). The [word list guide](index/README.md#checking-the-words-in-lean) explains how to check one file or the full set.

After building the library, create a new report outside the tracked index and compare it with the previous counts.

```sh
python3 scripts/export.py > .lake/statements.json
python3 scripts/paragraphs.py --register .lake/statements.json --json > .lake/summary.json
diff -u index/summary.json .lake/summary.json
```

Review any differences against the changed sources. For a new edition, update the report with the reviewed counts, then run `python3 scripts/paragraphs.py --register .lake/statements.json --check`. Keep the proof, statement dossier and index changes together.
