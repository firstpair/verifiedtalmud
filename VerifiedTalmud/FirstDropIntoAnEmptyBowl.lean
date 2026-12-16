import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 145a:1. Ravina’s objection from 144b contrasts the exact measure with a larger one. In the empty bowl case an exact egg-bulk fails the strict test while one further drop suffices. In an empty bowl juice retains liquid status. Restrict the model to the transfer route under discussion. Squeezing directly into food supplies no such route. -/
namespace Talmud.FirstDropIntoAnEmptyBowl
open Catalog

def words : List String := ["כביצה", "מכוונת", "טהור", "הא", "יותר", "מכביצה", "טמא", "ואי", "אמרת", "משקה", "הבא", "לאוכל", "אוכל", "הוא", "במאי", "איתכשר", "הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "בסוחט", "לתוך", "הקערה"]

abbrev transfer885 (amount egg : Nat) (empty : Bool) := egg < amount ∧ empty = true

def inPassage (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 16).take 6 = ["הוא", "מותיב", "לה", "והוא", "מפרק", "לה"]) else
  false

theorem textualCase (egg : Nat) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 0).take 7 = ["כביצה", "מכוונת", "טהור", "הא", "יותר", "מכביצה", "טמא"]) ∧
    (¬ transfer885 egg egg true ∧ transfer885 (egg+1) egg true) := by
  refine ⟨by decide, ?_⟩
  simp [transfer885]

theorem consequence (amount egg : Nat) (empty : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 9).take 5 = ["משקה", "הבא", "לאוכל", "אוכל", "הוא"] ∧
     (words.drop 16).take 9 = ["הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "בסוחט", "לתוך", "הקערה"]) ∧
    (egg < amount → (transfer885 amount egg empty ↔ empty = true)) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [transfer885, h]

end Talmud.FirstDropIntoAnEmptyBowl
