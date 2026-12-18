import VerifiedTalmud.Catalog
/-! 83b:19. The difference between two views. Yes. -/
namespace Talmud.PracticalDifferenceBetweenThem
open Catalog

def words : List String := ["מאי", "בינייהו", "איכא", "בינייהו"]

abbrev differ2587 (views : Nat) : Bool := views == 2

theorem textualCase  :
    ((words.drop 0).take 2 = ["מאי", "בינייהו"]) ∧
    (differ2587 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["איכא", "בינייהו"]) ∧
    (differ2587 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PracticalDifferenceBetweenThem
