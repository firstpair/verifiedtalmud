import VerifiedTalmud.Catalog
/-! 4b:6. When the last examination was more than twenty-four hours ago, impurity reaches back only twenty-four hours. The number is the hours since her last examination. When she examined herself within twenty-four hours, impurity reaches back only to that examination. -/
namespace Talmud.TwentyFourHoursAndTheLastExamination
open Catalog

def words : List String := ["אלא", "מעת", "לעת", "ממעטת", "על", "יד", "מפקידה", "לפקידה", "ומפקידה", "לפקידה", "ממעטת", "על", "יד", "מעת", "לעת"]

abbrev retro (hoursSinceExam : Nat) : Nat := min 24 hoursSinceExam

theorem textualCase (h : Nat) :
    ((words.drop 0).take 8 = ["אלא", "מעת", "לעת", "ממעטת", "על", "יד", "מפקידה", "לפקידה"]) ∧
    (24 ≤ h → retro h = 24) := by
  refine ⟨by decide, ?_⟩
  unfold retro
  omega

theorem consequence (h : Nat) :
    ((words.drop 8).take 7 = ["ומפקידה", "לפקידה", "ממעטת", "על", "יד", "מעת", "לעת"]) ∧
    (h ≤ 24 → retro h = h) := by
  refine ⟨by decide, ?_⟩
  unfold retro
  omega

end Talmud.TwentyFourHoursAndTheLastExamination
