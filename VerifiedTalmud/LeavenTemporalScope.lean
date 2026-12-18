import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 28a:11. Rabbi Yehuda distinguishes the additional consequence during Passover from the common prohibition on either side.
MODEL: For a single act assume the three named time classes are exhaustive and disjoint. Compare the two consequences without extending the ruling to other parties or ownership.
-/
namespace Talmud.LeavenTemporalScope
open Catalog

def test (v : Person) (b i a m : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (((b ∧ ¬i ∧ ¬a) ∨ (i ∧ ¬b ∧ ¬a) ∨ (a ∧ ¬b ∧ ¬i)) ∧ (m ↔ i))

def attribution11 : List String := ["גמ׳", "מני", "מתניתין", "לא", "רבי", "יהודה", "ולא", "רבי", "שמעון", "ולא", "רבי", "יוסי", "הגלילי", "מאי", "היא", "דתניא", "חמץ", "בין", "לפני", "זמנו", "בין", "לאחר", "זמנו", "עובר", "עליו", "בלאו", "תוך", "זמנו", "עובר", "עליו", "בלאו", "וכרת", "דברי", "רבי", "יהודה"]

def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((attribution11.drop 6).take 3 = ["ולא", "רבי", "שמעון"]) else
  if p = «rabbi-yose-hagelili» then decide ((attribution11.drop 10).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  false

theorem criterion (b i a m : Prop) (h : test «rabbi-yehudah-b-ilai» b i a m) :
    (participant «shimon-bar-yochai» = true ∧
     participant «rabbi-yose-hagelili» = true) ∧
    (¬m ↔ (b ↔ ¬a)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (b i a m : Prop) (h : test «rabbi-yehudah-b-ilai» b i a m) :
    (participant «shimon-bar-yochai» = true ∧
     participant «rabbi-yose-hagelili» = true) ∧
    (test «rabbi-yehudah-b-ilai» a i b m ∧ (m → ¬b ∧ ¬a)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.LeavenTemporalScope
