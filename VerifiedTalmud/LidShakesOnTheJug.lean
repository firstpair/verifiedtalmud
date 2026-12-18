import VerifiedTalmud.Catalog
/-! 26a:1. The flag says whether the lid at the jug’s mouth shakes. It does not count. -/
namespace Talmud.LidShakesOnTheJug
open Catalog

def words : List String := ["כדנייד", "נכתמא", "אפומיה", "דחצבא"]

abbrev harmful2485 (lidShakes : Bool) : Bool := lidShakes

theorem textualCase  :
    ((words.drop 0).take 2 = ["כדנייד", "נכתמא"]) ∧
    (harmful2485 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["אפומיה", "דחצבא"]) ∧
    (harmful2485 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LidShakesOnTheJug
