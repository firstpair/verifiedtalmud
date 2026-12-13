import VerifiedTalmud.Catalog

namespace Talmud.FestivalProceeds
open Catalog
set_option autoImplicit false

def funds (p : Person) (f m a : Prop) := p=«rabi» ∧ ((a ↔ f ∨ m))

theorem expansion (f m a : Prop) (x : funds «rabi» f m a) : (a ∧ ¬f ↔ m ∧ ¬f) ∧ (f → a) := by
  unfold funds at *
  grind

theorem distinguish (f m : Prop) : (funds «rabi» f m True ∧ funds «rabi» f False True ∧ funds «rabi» False m True) ↔ f ∧ m := by
  unfold funds at *
  grind

end Talmud.FestivalProceeds
