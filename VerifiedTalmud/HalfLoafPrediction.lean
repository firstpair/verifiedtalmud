import VerifiedTalmud.Catalog

namespace Talmud.HalfLoafPrediction
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 6:9:13.
MODELING: The astrologer's initial prediction concerns the departure and return of two students. Compare the original conditional with a retrospective exception for the gift of half a loaf. The latter models a proposed explanation of the report without proving causation. -/

def forecast (depart : Prop) (returnBoth : Prop) := depart → ¬returnBoth

def qualified (depart : Prop) (returnBoth : Prop) (gaveHalf : Prop) := depart ∧ ¬gaveHalf → ¬returnBoth

theorem exactEffectOfTheException (depart : Prop) (returnBoth : Prop) (gaveHalf : Prop) : (qualified depart returnBoth gaveHalf ∧ ¬forecast depart returnBoth) ↔ depart ∧ returnBoth ∧ gaveHalf := by
  unfold forecast qualified at *
  grind

theorem whatTheWitnessesCannotSettle (depart : Prop) (gaveHalf : Prop) : depart → gaveHalf → qualified depart True gaveHalf ∧ qualified depart False gaveHalf ∧ ¬forecast depart True ∧ forecast depart False := by
  unfold forecast qualified at *
  grind

end Talmud.HalfLoafPrediction
