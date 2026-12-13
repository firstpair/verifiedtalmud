import VerifiedTalmud.Catalog

namespace Talmud.CourtyardJewels
open Catalog
set_option autoImplicit false

def court (p : Person) (l c a : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((c ↔ ¬l) ∧ ¬a)

theorem split (l c a : Prop) (x : court «rabbi-eliezer-b-hyrcanus» l c a) : (c ∧ ¬a ↔ ¬l) ∧ (c ↔ ¬a ∧ ¬l) := by
  unfold court at *
  grind

theorem evidence (l c : Prop) (x : court «rabbi-eliezer-b-hyrcanus» l c False) (h : ¬c) : l ∧ ¬court «rabbi-eliezer-b-hyrcanus» False c False := by
  unfold court at *
  grind

end Talmud.CourtyardJewels
