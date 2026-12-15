import VerifiedTalmud.Catalog
/-! 13b:19. The Paschal offering and circumcision are positive commands. The passage gives absence of both a prohibition and an offering for their omission. It tests necessity alone. It excludes liability without a warning while leaving both possibilities open with one. This is a question in the argument. -/
namespace Talmud.WarningAndTheTwoPositiveCommands
open Catalog

def words : List String := ["ודלמא", "אזהרה", "לקרבן", "דהא", "פסח", "ומילה", "דלית", "בהו", "אזהרה", "לא", "מייתי", "קרבן"]

abbrev examples := ["פסח","ומילה"]
abbrev compatible (warning offering : Bool) := !offering || warning

theorem textualCase  :
    ((words.drop 3).take 9 = ["דהא", "פסח", "ומילה", "דלית", "בהו", "אזהרה", "לא", "מייתי", "קרבן"]) ∧
    ((words.drop 4).take 2 = examples ∧ compatible false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    ((words.drop 0).take 3 = ["ודלמא", "אזהרה", "לקרבן"]) ∧
    (compatible false o = !o ∧ compatible true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WarningAndTheTwoPositiveCommands
