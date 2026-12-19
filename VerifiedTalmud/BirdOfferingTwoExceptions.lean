import VerifiedTalmud.Catalog
/-! 106b:22. A bird burnt offering supplies a candidate for the category entirely burned. Among the three portions under consideration, only its remaining body goes on the fire. The reply is completed by the crop and feathers on 107a:1. Either one supplies a counterexample to an unrestricted claim. -/
namespace Talmud.BirdOfferingTwoExceptions
open Catalog

def words : List String := ["והא", "איכא", "עולת", "העוף", "איכא"]

def context107ap1 : List String := ["מוראה", "ונוצה"]
inductive Portion where
  | body | crop | feathers
  deriving DecidableEq
def goesOnFire (p : Portion) := decide (p = .body)

theorem textualCase (p : Portion) :
    ((words.drop 0).take 4 = ["והא", "איכא", "עולת", "העוף"]) ∧
    ((context107ap1.drop 0).take 2 = ["מוראה", "ונוצה"] ∧ (goesOnFire p = true ↔ p = .body)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 2).take 3 = ["עולת", "העוף", "איכא"]) ∧
    ((context107ap1.drop 0).take 2 = ["מוראה", "ונוצה"] ∧ ((goesOnFire .crop = false ∧ goesOnFire .feathers = false) ∧ ¬(∀ p, goesOnFire p = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have h1 := h .crop
  contradiction

end Talmud.BirdOfferingTwoExceptions
