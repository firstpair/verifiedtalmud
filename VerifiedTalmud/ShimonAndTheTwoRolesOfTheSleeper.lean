import VerifiedTalmud.Catalog
/-! 86a:14. Restrict attention to an incident involving one sleeping and one wakeful participant. Liability in the quoted pair changes exactly when exchanging the roles actually exchanges those states. The model records only the affirmative example. Both cited cases have one sleeper but opposite outcomes. No test using just the count can reproduce both, even without any assumptions about two awake people. -/
namespace Talmud.ShimonAndTheTwoRolesOfTheSleeper
open Catalog

def words : List String := ["והא", "מדקתני", "סיפא", "המבייש", "את", "הישן", "חייב", "וישן", "שבייש", "פטור", "ולא", "קתני", "סומא", "שבייש", "פטור", "מכלל", "דלא", "שנא", "הכי", "ולא", "שנא", "הכי", "אלא", "מחוורתא", "מתניתין", "רבי", "שמעון", "היא:"]

def assessed (actorAsleep recipientAsleep : Bool) := (!actorAsleep) && recipientAsleep

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 25).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (x y : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 7 = ["המבייש", "את", "הישן", "חייב", "וישן", "שבייש", "פטור"]) ∧
    (assessed x y ≠ assessed y x ↔ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 4 = ["המבייש", "את", "הישן", "חייב"] ∧
     (words.drop 7).take 3 = ["וישן", "שבייש", "פטור"] ∧
     (words.drop 23).take 5 = ["מחוורתא", "מתניתין", "רבי", "שמעון", "היא:"]) ∧
    (¬ ∃ f : Nat → Bool, ∀ x y, x ≠ y → f (x.toNat + y.toNat) = assessed x y) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true false (by decide)).symm.trans (h false true (by decide)); contradiction

end Talmud.ShimonAndTheTwoRolesOfTheSleeper
