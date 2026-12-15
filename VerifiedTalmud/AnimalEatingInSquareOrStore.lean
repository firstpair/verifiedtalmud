import VerifiedTalmud.Catalog
/-! 19b:13–14. Spot 0 is the open square, 1 its sides, 2 the store entrance, 3 inside the store. In the square he pays only the benefit his animal had. Inside the store counts as the injured party’s property, so he pays the full damage. -/
namespace Talmud.AnimalEatingInSquareOrStore
open Catalog

def paragraph13 : List String := ["ואם", "נהנית", "משלמת", "מה", "שנהנית"]
def paragraph14 : List String := ["כיצד", "משלמת", "מה", "שנהנית", "אכלה", "מתוך", "הרחבה", "משלמת", "מה", "שנהנית", "מצדי", "הרחבה", "משלמת", "מה", "שהזיקה", "מפתח", "החנות", "משלמת", "מה", "שנהנית", "מתוך", "החנות", "משלמת", "מה", "שהזיקה"]

def words : List String := paragraph13 ++ paragraph14
abbrev payment (spot benefit damage : Nat) : Nat := if spot = 0 ∨ spot = 2 then benefit else damage

theorem textualCase (b d : Nat) :
    ((words.drop 0).take 5 = ["ואם", "נהנית", "משלמת", "מה", "שנהנית"]) ∧
    (payment 0 b d = b) := by
  refine ⟨by decide, ?_⟩
  simp [payment]

theorem consequence (b d : Nat) :
    ((words.drop 25).take 5 = ["מתוך", "החנות", "משלמת", "מה", "שהזיקה"]) ∧
    (payment 3 b d = d) := by
  refine ⟨by decide, ?_⟩
  simp [payment]

end Talmud.AnimalEatingInSquareOrStore
