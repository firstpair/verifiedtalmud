import VerifiedTalmud.Catalog
/-! 124b:25. The heading identifies a human corpse. The contact rule continues at 125a:1, where both sealed and pierced are included. The comparison with the carcass below uses 125a:2. Compare only the two stated classes of thigh bone with qualifying marrow. The continuation distinguishes them in the sealed case. -/
namespace Talmud.CorpseBoneAtTheMishnaBoundary
open Catalog

def words : List String := ["מתני׳", "קולית", "המת"]

abbrev contact1639 (human pierced : Bool) := human || pierced
abbrev corpse1639 := contact1639 true
abbrev carcass1639 := contact1639 false

theorem textualCase  :
    ((words.drop 0).take 3 = ["מתני׳", "קולית", "המת"]) ∧
    (words.drop 1 = ["קולית","המת"] ∧ corpse1639 false = corpse1639 true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 1).take 2 = ["קולית", "המת"]) ∧
    (corpse1639 p ≠ carcass1639 p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CorpseBoneAtTheMishnaBoundary
