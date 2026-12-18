import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
# Sukkah 2b:5–13 and 3a:8–9

MODELING: square floors, all lengths in common ticks. The parameter
four measures four cubits, so five times four measures twenty cubits.
The smaller threshold is the side needed for head, most of the body
and table. No conversion into handbreadths is assumed. Hold all
other structural tests fixed. The reports are alternatives.
-/

namespace Talmud.Shelter
open Catalog

structure Booth where
  four : Nat
  minimum : Nat
  side : Nat
  height : Nat
  reachesRoof : Bool
  positive : 0 < minimum
  smaller : minimum < four
  adequate : minimum ≤ side

/-- DISPUTE: three reports in Rav's name about when Rabbi Yehuda
and the Rabbis disagree on excessive height. Follow the resolution
in 2b:12–13 that retains a common minimum and includes exactly
four cubits in Rav Huna's disputed interval. -/
def contested (reporter : Person) (b : Booth) : Prop :=
  5 * b.four < b.height ∧
    ((reporter = «rabbi-yoshiah» ∧ b.reachesRoof = false) ∨
     (reporter = «rav-huna» ∧ b.side ≤ b.four) ∨
     (reporter = «rav-hanan-b-rabbah» ∧ b.side = b.minimum))

private def attribution5 : List String := ["כמאן", "אזלא", "הא", "דאמר", "ר'", "יאשיה", "אמר", "רב", "מחלוקת", "בשאין", "דפנות", "מגיעות", "לסכך", "אבל", "דפנות", "מגיעות", "לסכך", "אפילו", "למעלה", "מעשרים", "אמה", "כשרה", "כמאן"]
def attribution6 : List String := ["כרבה", "דאמר", "משום", "דלא", "שלטא", "בה", "עינא", "וכיון", "דדפנות", "מגיעות", "לסכך", "משלט", "שלטא", "בה", "עינא"]
def attribution8 : List String := ["כרבי", "זירא", "דאמר", "משום", "צל", "הוא", "וכיון", "דרויחא", "איכא", "צל", "סוכה"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution5.drop 6).take 2 = ["אמר", "רב"]) else
  if p = «rabbah-b-nachmani» then decide ((attribution6.drop 0).take 1 = ["כרבה"]) else
  if p = «rav-zera» then decide ((attribution8.drop 0).take 2 = ["כרבי", "זירא"]) else
  false

theorem walls (b : Booth) :
    contested «rabbi-yoshiah» b ↔
    5 * b.four < b.height ∧ b.reachesRoof = false := by
  simp [contested, «rabbi-yoshiah», «rav-huna», «rav-hanan-b-rabbah»]

private theorem huna (b : Booth) :
    contested «rav-huna» b ↔ 5 * b.four < b.height ∧ b.side ≤ b.four := by
  simp [contested, «rabbi-yoshiah», «rav-huna», «rav-hanan-b-rabbah»]

private theorem hanan (b : Booth) :
    contested «rav-hanan-b-rabbah» b ↔ 5 * b.four < b.height ∧ b.side = b.minimum := by
  simp [contested, «rabbi-yoshiah», «rav-huna», «rav-hanan-b-rabbah»]

theorem nested_ranges (b : Booth) (h : contested «rav-hanan-b-rabbah» b) :
    contested «rav-huna» b := by
  rw [hanan] at h
  rw [huna]
  have := b.smaller
  omega

theorem separating_band (b : Booth) :
    (contested «rav-huna» b ∧ ¬ contested «rav-hanan-b-rabbah» b) ↔
    5 * b.four < b.height ∧ b.minimum < b.side ∧ b.side ≤ b.four := by
  rw [huna, hanan]
  have := b.adequate
  omega

theorem all_dispute (b : Booth) :
    (participant «rav» = true ∧
     participant «rabbah-b-nachmani» = true ∧
     participant «rav-zera» = true) ∧
    ((contested «rabbi-yoshiah» b ∧ contested «rav-huna» b ∧
      contested «rav-hanan-b-rabbah» b) ↔
    5 * b.four < b.height ∧ b.reachesRoof = false ∧ b.side = b.minimum) := by
  refine ⟨by decide, ?_⟩
  rw [walls, huna, hanan]
  have := b.smaller
  grind

theorem none_dispute (b : Booth) (tall : 5 * b.four < b.height) :
    (participant «rav» = true ∧
     participant «rabbah-b-nachmani» = true ∧
     participant «rav-zera» = true) ∧
    ((¬ contested «rabbi-yoshiah» b ∧ ¬ contested «rav-huna» b ∧
      ¬ contested «rav-hanan-b-rabbah» b) ↔
    b.reachesRoof = true ∧ b.four < b.side) := by
  refine ⟨by decide, ?_⟩
  rw [walls, huna, hanan]
  have := b.smaller
  cases h : b.reachesRoof <;> simp [tall] <;> omega

theorem dimensions_insufficient (b : Booth) (tall : 5 * b.four < b.height) :
    (participant «rav» = true ∧
     participant «rabbah-b-nachmani» = true ∧
     participant «rav-zera» = true) ∧
    (contested «rabbi-yoshiah» { b with reachesRoof := false } ∧
    ¬ contested «rabbi-yoshiah» { b with reachesRoof := true } ∧
    (contested «rav-huna» { b with reachesRoof := false } ↔
     contested «rav-huna» { b with reachesRoof := true })) := by
  refine ⟨by decide, ?_⟩
  simp [walls, huna, tall]

/-- SOURCE: a different question in 3a. Rabbi Yehuda HaNasi's four
cubits are a minimum for the floor itself. Compare the two tests
without asserting that a single speaker holds both positions. -/
def floorPasses (p : Person) (b : Booth) : Prop :=
  p = «rabi» ∧ b.four ≤ b.side

theorem four_exactly (b : Booth) (tall : 5 * b.four < b.height) :
    (floorPasses «rabi» b ∧ contested «rav-huna» b) ↔ b.side = b.four := by
  rw [huna]
  simp [floorPasses, tall]
  omega

end Talmud.Shelter
