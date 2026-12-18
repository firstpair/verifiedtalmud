import VerifiedTalmud.Catalog
/-! 22a:2. A dog; the flag says whether the damage is by eating. A cake. -/
namespace Talmud.DogTookACake
open Catalog

def words : List String := ["הכלב", "שנטל:"]

abbrev fullForCake3276 (eating : Bool) : Bool := eating

theorem textualCase  :
    ((words.drop 0).take 1 = ["הכלב"]) ∧
    (fullForCake3276 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["שנטל:"]) ∧
    (fullForCake3276 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DogTookACake
