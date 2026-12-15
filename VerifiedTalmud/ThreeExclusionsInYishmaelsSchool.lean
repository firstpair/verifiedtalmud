import VerifiedTalmud.Catalog
/-! 28b:18. These are independent grounds for exclusion in the school’s reading. No other eligibility conditions are evaluated. Compare the full list with checking only sickness and age. The text groups three terms without requiring a particular pairing. -/
namespace Talmud.ThreeExclusionsInYishmaelsSchool
open Catalog

def words : List String := ["ותנא", "דבי", "ר'", "ישמעאל", "מן", "הבהמה", "מן", "הבקר", "ומן", "הצאן", "מאי", "דריש", "בהו", "מיבעי", "ליה", "פרט", "לחולה", "זקן", "ומזוהם"]

abbrev excluded (sick old foul : Bool) := sick || old || foul

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 3).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (s o f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 15).take 4 = ["פרט", "לחולה", "זקן", "ומזוהם"]) ∧
    (excluded s o f = false ↔ s = false ∧ o = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> cases f <;> decide

theorem consequence (s o f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 6 = ["מן", "הבהמה", "מן", "הבקר", "ומן", "הצאן"] ∧
     (words.drop 15).take 4 = ["פרט", "לחולה", "זקן", "ומזוהם"]) ∧
    (excluded s o f ≠ excluded s o false ↔ s = false ∧ o = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> cases f <;> decide

end Talmud.ThreeExclusionsInYishmaelsSchool
