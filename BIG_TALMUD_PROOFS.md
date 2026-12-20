# The world as a pot lid

Two of the 108,090 Lean targets in the Talmud translation pushed AnTT past its usual memory limit. Both come from one short passage, [Pesachim 94a:9](https://www.sefaria.org/Pesachim.94a.9). Both fit in the same [Lean file](VerifiedTalmud/WorldAsALidForGehenna.lean).

The passage asks us to imagine the whole world as a pot lid over Gehenna. How small would that make the world? Start with Egypt, a square measuring 400 parasangs on each side. In the formalization each successive region has sixty times the **area** of the preceding one. Multiplying both side lengths by sixty at each step would give a different story.

| Region | Area in square parasangs | Multiple of the world's area |
|---|---:|---:|
| Egypt | 160,000 | 1/3,600 |
| Cush | 9,600,000 | 1/60 |
| World | 576,000,000 | 1 |
| Garden | 34,560,000,000 | 60 |
| Eden | 2,073,600,000,000 | 3,600 |
| Gehenna | 124,416,000,000,000 | 216,000 |

The striking thing is that you can answer the question without calculating the last number. From the world to the garden, then to Eden, then to Gehenna, there are three steps. Their combined factor is 60³, or **216,000**.

## What the two proofs establish

Both declarations live in the namespace `Talmud.WorldAsALidForGehenna`. The [statement register](statements/WorldAsALidForGehenna.json) pairs each one with a question about the passage.

- **`textualCase`** checks the nine words beginning at the second word of the stored passage, including the two measurements of 400 parasangs. It proves that Egypt's area is 160,000 and that the world's area is 3,600 times Egypt's.
- **`consequence`** checks the seven words beginning at the 31st word, “נמצא כל העולם כולו ככיסוי קדירה לגיהנם”. It proves that Gehenna's area is 60³ times the world's and that the world is strictly smaller.

Lean checks those slices against the stored list of Hebrew words. The ratios enter through the definitions of the regions. The formal result establishes what follows from those definitions. The pot lid is the passage's analogy. The model has no geometry of lids or pots.

## Why a two-line proof can be expensive

Each original proof uses `decide` twice, once for the quotation and once for the arithmetic. The translated proof terms show how much calculation that second call requested. The first contains a Boolean equality test on 576,000,000. The second compares 576,000,001 with 124,416,000,000,000 to establish the strict inequality.

The AnTT checker reported `ResourceLimit` at 8 GiB per task, then again at 13 GiB in an isolated run. The other 55 targets from the original batch passed separately. A resource refusal leaves the theorem unverified. The size of those two integers alone does not explain the memory use. The expensive part to investigate is how the checker evaluates the translated evidence.

## A smaller argument

Keep the original statements and the Hebrew checks. Prove three reusable facts about an arbitrary natural number n.

1. **Two steps.** Reassociate 60 × (60 × n) as (60 × 60) × n. Only the coefficient needs to reduce to 3,600.
2. **Three steps.** Reassociate 60 × (60 × (60 × n)) as 60³ × n. Apply this lemma to the world without first calculating its area.
3. **One strict increase.** For positive n, multiply 1 < 60 by n to obtain n < 60 × n. Establish positivity from the original factors, then chain this inequality from the world through the garden and Eden to Gehenna.

The positivity hypothesis matters. If the world had area zero, the ratio equation would still hold, but the strict inequality would fail.

## What happened when we tried it

On December 20, 2026, we tested a scratch copy of revision `9ff67c7907c670927e0779bbe252638bd9e3b797`. Lean 4.35.0 accepted the revised proofs with `-E hasSorry`. We then translated the two named targets together and ran the same AnTT check with one job and a **4 GiB per-task limit**.

Both targets passed in **7 seconds** of translation and checking. All 276 declarations passed, each kernel checked 4,682 items, and the omission report was empty. Both axiom reports list `Prim.Axiom.lem`. The 4 GiB figure is the configured limit, not a measured peak. The revised proofs are now in this repository. Their [separate batch](AnTT/batches/VerifiedTalmud.WorldAsALidForGehenna-lemmas.json) completes the 108,090 registered targets.

The exact diff below adds three lemmas and replaces only the two arithmetic calls to `decide`. Neither theorem statement changes.

```diff
--- a/VerifiedTalmud/WorldAsALidForGehenna.lean
+++ b/VerifiedTalmud/WorldAsALidForGehenna.lean
@@ -14,2 +14,13 @@
 
+theorem scale2 (n : Nat) : 60 * (60 * n) = 3600 * n :=
+  (Nat.mul_assoc 60 60 n).symm
+
+theorem scale3 (n : Nat) : 60 * (60 * (60 * n)) = 60 ^ 3 * n := by
+  rw [← Nat.mul_assoc 60 60, ← Nat.mul_assoc 3600 60]
+
+theorem larger (n : Nat) (h : 0 < n) : n < 60 * n :=
+  calc
+    n = 1 * n := (Nat.one_mul n).symm
+    _ < 60 * n := Nat.mul_lt_mul_of_pos_right (by decide) h
+
 theorem textualCase  :
@@ -18,3 +29,3 @@
   refine ⟨by decide, ?_⟩
-  decide
+  exact ⟨by decide, scale2 egypt⟩
 
@@ -24,3 +35,6 @@
   refine ⟨by decide, ?_⟩
-  decide
+  have pos : 0 < world := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (by decide)))
+  have g := Nat.mul_pos (show 0 < 60 by decide) pos
+  have e := Nat.mul_pos (show 0 < 60 by decide) g
+  exact ⟨scale3 world, Nat.lt_trans (larger world pos) (Nat.lt_trans (larger garden g) (larger eden e))⟩
 
```
