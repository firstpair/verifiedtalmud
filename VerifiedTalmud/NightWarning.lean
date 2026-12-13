import VerifiedTalmud.Catalog

namespace Talmud.NightWarning
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 3:4:14–15.
MODELING: Contrast the warning to the traveler in the first narrative with the scope of the shipboard permission in the next. Compare the two treatments of danger before washing, without identifying the two teachers. -/

def traveler (p : Person) (danger : Prop) (disclosed : Prop) (warning : Prop) := p=«rabbi-yose-b-chalafta» ∧ danger ∧ disclosed ∧ warning

def ship (p : Person) (danger : Prop) (eat : Prop) (drink : Prop) := p=«rebbi-yose-b-yose» ∧ (eat ↔ danger) ∧ (drink ↔ danger)

theorem compatibility (danger : Prop) (disclosed : Prop) (warning : Prop) (eat : Prop) (drink : Prop) : traveler «rabbi-yose-b-chalafta» danger disclosed warning → ship «rebbi-yose-b-yose» danger eat drink → warning ∧ eat ∧ drink ∧ ¬(disclosed → ¬warning) := by
  unfold traveler ship at *
  grind

theorem arrivalAtSafety (a : Prop) (b c d : Prop) : ship «rebbi-yose-b-yose» True a b → ship «rebbi-yose-b-yose» False c d → (a ∧ b) ∧ ¬(c ∨ d) := by
  unfold ship at *
  grind

end Talmud.NightWarning
