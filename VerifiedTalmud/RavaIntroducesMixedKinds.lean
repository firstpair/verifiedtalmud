import VerifiedTalmud.Catalog
/-! 100a:9. Read the two-word attribution with 100b opening. Model the proposed configuration with like food and another kind both present. Removing either accompanying kind defeats this particular description. No nullification threshold follows from the attribution alone. -/
namespace Talmud.RavaIntroducesMixedKinds
open Catalog

def words : List String := ["רבא", "אמר"]

abbrev mixed (removed same other : Bool) := !removed && same && other

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (s o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["רבא", "אמר"]) ∧
    (mixed false s o = true ↔ s = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

theorem consequence (r s o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["רבא", "אמר"]) ∧
    (mixed r false o = false ∧ mixed r s false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> cases o <;> decide

end Talmud.RavaIntroducesMixedKinds
