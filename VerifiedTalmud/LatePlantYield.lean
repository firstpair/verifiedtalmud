import VerifiedTalmud.Catalog

namespace Talmud.LatePlantYield
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 2:4:3.
MODELING: Model the Tyre case and the objection from Eleazar’s no-extension rule on the assumption that fruit disposal is an added sanction. -/

def tyre (days : Nat) (remains : Prop) (discard : Prop) := days<30 ∧ remains → discard

def limitRule (p : Person) (days : Nat) (remains : Prop) (discard : Prop) := p=«rabbi-elazar-b-pedat» ∧ (days<30 ∧ remains → ¬discard)

theorem collision (days : Nat) (remains : Prop) (discard : Prop) : ¬(tyre days remains discard ∧ limitRule «rabbi-elazar-b-pedat» days remains discard) ↔ days<30 ∧ remains := by
  unfold tyre limitRule at *
  grind

theorem boundaryRelief (days : Nat) (remains : Prop) (discard : Prop) : ¬(tyre days remains discard ∧ limitRule «rabbi-elazar-b-pedat» days remains discard) → tyre (days+1) remains discard → limitRule «rabbi-elazar-b-pedat» (days+1) remains discard → days=29 := by
  unfold tyre limitRule at *
  grind

end Talmud.LatePlantYield
