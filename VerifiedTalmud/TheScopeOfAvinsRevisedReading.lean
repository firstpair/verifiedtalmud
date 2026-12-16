import VerifiedTalmud.Catalog
/-! 30b:1. The clause completes Rabbi Avin’s proposed reading on 30a. The repeated demonstrative frames the relation between two participants. Model the two directions of possible interference, without assuming either occurred. The instruction on 30a concerns whether to entertain that possibility. -/
namespace Talmud.TheScopeOfAvinsRevisedReading
open Catalog

def words : List String := ["שמא", "ידרוסו", "זה", "על", "זה"]

abbrev possible145 (left right : Bool) := left || right

theorem textualCase  :
    ((words.drop 0).take 5 = ["שמא", "ידרוסו", "זה", "על", "זה"]) ∧
    (words.take 1 = ["שמא"] ∧ words.drop 2 = ["זה","על","זה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 2).take 3 = ["זה", "על", "זה"]) ∧
    (possible145 a b = possible145 b a ∧ (possible145 a b = false ↔ a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheScopeOfAvinsRevisedReading
