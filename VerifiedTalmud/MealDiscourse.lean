import VerifiedTalmud.Catalog

namespace Talmud.MealDiscourse
open Catalog

/- SOURCE: Taanit 5b:8–9.
MODELING: Yohanan’s instruction as reported by Yitzhak. Model the meal as lasting up to its completion and consider a teaching begun during that interval or later. -/

def deferred (p : Person) (speech : Nat) (endMeal : Nat) := p=«rabbi-yochanan-b-napacha» ∧ endMeal≤speech

theorem waitingInterval (speech : Nat) (endMeal : Nat) (delay : Nat) : ¬deferred «rabbi-yochanan-b-napacha» speech endMeal → (deferred «rabbi-yochanan-b-napacha» (speech+delay) endMeal ↔ endMeal-speech≤delay) := by
  unfold deferred at *
  grind

theorem earliestStart (speech : Nat) (endMeal : Nat) : ¬deferred «rabbi-yochanan-b-napacha» speech endMeal ∧ deferred «rabbi-yochanan-b-napacha» (speech+1) endMeal ↔ speech+1=endMeal := by
  unfold deferred at *
  grind

end Talmud.MealDiscourse
