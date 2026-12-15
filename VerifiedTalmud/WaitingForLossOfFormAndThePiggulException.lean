import VerifiedTalmud.Catalog
/-! 34b:1. Separate piggul from the ordinary bodily defect to test the school’s additional statement. Compare the extended set with the explicitly named blood and owner cases. -/
namespace Talmud.WaitingForLossOfFormAndThePiggulException
open Catalog

def words : List String := ["כל", "שפסולו", "בגופו", "ישרף", "מיד", "בדם", "ובבעלים", "תעובר", "צורתן", "ויוצאין", "לבית", "השריפה", "א\"ל", "האי", "תנא", "תנא", "דבי", "רבה", "בר", "אבוה", "הוא", "דאמר", "אפילו", "פיגול", "טעון", "עיבור", "צורה"]

inductive Defect62 where | body | blood | owners | piggul deriving DecidableEq
open Defect62
abbrev wait62 (d : Defect62) := d = blood ∨ d = owners
abbrev extended62 (d : Defect62) := wait62 d ∨ d = piggul

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 17).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (d : Defect62) :
    (inPassage «rabbah-b-avuha» = true ∧
     (words.drop 0).take 9 = ["כל", "שפסולו", "בגופו", "ישרף", "מיד", "בדם", "ובבעלים", "תעובר", "צורתן"]) ∧
    (d ≠ piggul → (¬ wait62 d ↔ d = body)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> simp [wait62]

theorem consequence (d : Defect62) :
    (inPassage «rabbah-b-avuha» = true ∧
     (words.drop 15).take 12 = ["תנא", "דבי", "רבה", "בר", "אבוה", "הוא", "דאמר", "אפילו", "פיגול", "טעון", "עיבור", "צורה"]) ∧
    ((extended62 d ∧ ¬ wait62 d) ↔ d = piggul) := by
  refine ⟨by decide, ?_⟩
  cases d <;> simp [extended62, wait62]

end Talmud.WaitingForLossOfFormAndThePiggulException
