import VerifiedTalmud.Catalog
/-! 25b:6–7. If the sprinkler collected, out of fondness for sprinkling he would not collect all the blood. The flags mark the sprinkler and his fondness. If the slaughterer collected, sometimes a non-priest slaughters, and he may not collect. The first flag marks a priestly slaughterer, the second collection by the slaughterer. -/
namespace Talmud.SlaughtererOrSprinklerReceives
open Catalog

def paragraph6 : List String := ["פייס", "השני", "וכו'", "איבעיא", "להו", "מי", "מקבל", "שוחט", "מקבל", "דאי", "אמרת", "זורק", "מקבל", "אגב", "חביבותיה", "לא", "מקבל", "ליה", "לכוליה", "דם"]
def paragraph7 : List String := ["או", "דילמא", "זורק", "מקבל", "דאי", "אמרת", "שוחט", "מקבל", "זימנין", "דשחיט", "זר"]

def words : List String := paragraph6 ++ paragraph7
abbrev collectsAll (isSprinkler fond : Bool) : Bool := !(isSprinkler && fond)
abbrev mayCollect (slaughtererPriest isSlaughterer : Bool) : Bool := !isSlaughterer || slaughtererPriest

theorem textualCase  :
    ((words.drop 13).take 7 = ["אגב", "חביבותיה", "לא", "מקבל", "ליה", "לכוליה", "דם"]) ∧
    (collectsAll true true = false ∧ collectsAll false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 28).take 3 = ["זימנין", "דשחיט", "זר"]) ∧
    (mayCollect false true = false ∧ mayCollect p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SlaughtererOrSprinklerReceives
