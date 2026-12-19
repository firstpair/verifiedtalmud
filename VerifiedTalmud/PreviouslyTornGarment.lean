import VerifiedTalmud.Catalog
/-! 26b:18. Assume the wearer presents an earlier tear as mourning for the present deceased. The earlier tear substitutes for the deceased’s honor while its appearance misleads the living. This models that combined description. -/
namespace Talmud.PreviouslyTornGarment
open Catalog

def words : List String := ["ת\"ר", "היוצא", "בבגד", "קרוע", "לפני", "המת", "הרי", "זה", "גוזל", "את", "המתים", "ואת", "החיים"]

def misrepresents (oldTear appearsNew : Bool) : Bool := oldTear && appearsNew

theorem textualCase  :
    ((words.drop 1).take 5 = ["היוצא", "בבגד", "קרוע", "לפני", "המת"]) ∧
    (misrepresents true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (oldTear appearsNew : Bool) :
    ((words.drop 6).take 7 = ["הרי", "זה", "גוזל", "את", "המתים", "ואת", "החיים"]) ∧
    (misrepresents oldTear appearsNew = true ↔ oldTear = true ∧ appearsNew = true) := by
  refine ⟨by decide, ?_⟩
  cases oldTear <;> cases appearsNew <;> decide

end Talmud.PreviouslyTornGarment
