import VerifiedTalmud.Catalog
/-! 13b:19. For the particular teruma case under discussion the respondents presume purity if the person stayed awake. The objection identifies a possible false negative. Absorption of a small drop could yield the same observation as no emission. -/
namespace Talmud.SleepAndTheLimitsOfObservation
open Catalog

def words : List String := ["אמרו", "לו", "לדברינו", "ישן", "טמא", "לא", "ישן", "טהור", "לדבריך", "שמא", "יראה", "טפה", "כחרדל", "ותבלע", "בכיס"]

abbrev observed330 (occurred absorbed : Bool) := occurred && !absorbed
abbrev presumed330 (slept : Bool) := !slept

theorem textualCase (s : Bool) :
    ((words.drop 2).take 6 = ["לדברינו", "ישן", "טמא", "לא", "ישן", "טהור"]) ∧
    (presumed330 s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 8).take 7 = ["לדבריך", "שמא", "יראה", "טפה", "כחרדל", "ותבלע", "בכיס"]) ∧
    (observed330 true true = observed330 false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SleepAndTheLimitsOfObservation
