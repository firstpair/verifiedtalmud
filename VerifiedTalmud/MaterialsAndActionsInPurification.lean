import VerifiedTalmud.Catalog
/-! 29a:11. Abaye distinguishes the ritual operations from the work of obtaining the materials. Track only the four activities in the comparison. The other mishna names the water and ashes. Read their value as the permitted fee for bringing and drawing, which is disjoint from payment for the rites. -/
namespace Talmud.MaterialsAndActionsInPurification
open Catalog

def words : List String := ["דיקא", "נמי", "דקתני", "הכא", "להזות", "ולקדש", "והתם", "קתני", "המקדש", "במי", "חטאת", "ובאפר", "חטאת", "שמע", "מינה:"]

def context29ap10 : List String := ["אמר", "אביי", "לא", "קשיא", "כאן", "בשכר", "הבאה", "ומלוי", "כאן", "בשכר", "הזאה", "וקידוש"]
inductive Service where
  | transport | draw | sprinkle | sanctify
  deriving DecidableEq
def compensable : Service → Bool
  | .transport | .draw => true
  | _ => false
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context29ap10.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (s : Service) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 4 = ["דקתני", "הכא", "להזות", "ולקדש"]) ∧
    (((context29ap10.drop 4).take 8 = ["כאן", "בשכר", "הבאה", "ומלוי", "כאן", "בשכר", "הזאה", "וקידוש"]) ∧ (compensable s = false ↔ s = .sprinkle ∨ s = .sanctify)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Service) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 7 = ["והתם", "קתני", "המקדש", "במי", "חטאת", "ובאפר", "חטאת"]) ∧
    (((context29ap10.drop 4).take 8 = ["כאן", "בשכר", "הבאה", "ומלוי", "כאן", "בשכר", "הזאה", "וקידוש"]) ∧ ((compensable s = true ↔ s = .transport ∨ s = .draw) ∧ ¬ (compensable s = true ∧ (s = .sprinkle ∨ s = .sanctify)))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MaterialsAndActionsInPurification
