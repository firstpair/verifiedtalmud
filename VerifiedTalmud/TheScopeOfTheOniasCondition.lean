import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 109a:11. Retain the unnumbered name. The concession addresses the nazirite before the separate treatment of the offering. Model the specified prior loss and compare the undertaking with and without the waiver. -/
namespace Talmud.TheScopeOfTheOniasCondition
open Catalog

def words : List String := ["ורב", "המנונא", "אמר", "לך", "נזיר", "כדקאמרת", "עולה", "על", "מנת", "שלא", "אתחייב", "באחריותה", "קאמר"]

abbrev concession := (words.drop 4).take 2
abbrev replaceDue (loss waiver : Bool) := loss && !waiver


def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((words.drop 0).take 2 = ["ורב", "המנונא"]) else
  false

theorem textualCase  :
    (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (((words.drop 0).take 6 = ["ורב", "המנונא", "אמר", "לך", "נזיר", "כדקאמרת"]) ∧
    (concession = ["נזיר","כדקאמרת"])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (((words.drop 6).take 7 = ["עולה", "על", "מנת", "שלא", "אתחייב", "באחריותה", "קאמר"]) ∧
    (replaceDue l false ≠ replaceDue l true ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TheScopeOfTheOniasCondition
