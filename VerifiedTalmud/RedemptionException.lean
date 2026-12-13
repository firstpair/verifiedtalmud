import VerifiedTalmud.Catalog

namespace Talmud.RedemptionException
open Catalog
set_option autoImplicit false

def responsibility (p : Person) (i g : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((i → ¬g) ∧ (¬i → g))

theorem contrast (i g j v : Prop) (h : responsibility «rabbi-eliezer-b-hyrcanus» i g) (k : responsibility «rabbi-eliezer-b-hyrcanus» j v) : (g ↔ v) ↔ (i ↔ j) := by
  unfold responsibility at *
  grind

theorem limit (i g : Prop) (h : responsibility «rabbi-eliezer-b-hyrcanus» i g) : (i ∨ g) ∧ ¬(i ↔ g) ∧ (¬g → i) := by
  unfold responsibility at *
  grind

end Talmud.RedemptionException
