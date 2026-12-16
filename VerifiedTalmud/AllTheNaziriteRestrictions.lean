import VerifiedTalmud.Catalog
/-! 37b:18. The continuation on 38a applies it to the scope of the vow. All three kinds of restriction must be accepted. The discussion contrasts scope of the undertaking with combining quantities. Omitting any category prevents this vow taking effect. -/
namespace Talmud.AllTheNaziriteRestrictions
open Catalog

def words : List String := ["ור\"ש"]

abbrev vow270 (wine hair impurity : Bool) := wine && hair && impurity

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["ור\"ש"]) else
  false

theorem textualCase (w h i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 1 = ["ור\"ש"]) ∧
    (vow270 w h i = true ↔ w = true ∧ h = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases h <;> cases i <;> decide

theorem consequence (w h i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 1 = ["ור\"ש"]) ∧
    (w.toNat + h.toNat + i.toNat = 2 → vow270 w h i = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases h <;> cases i <;> decide

end Talmud.AllTheNaziriteRestrictions
