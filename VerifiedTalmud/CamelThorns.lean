import VerifiedTalmud.Catalog

namespace Talmud.CamelThorns
open Catalog
set_option autoImplicit false

def useful (p : Person) (l a : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ (l ∨ a)

theorem regional (l a : Prop) (x : a) : useful «rabbi-eliezer-b-hyrcanus» l a ∧ (useful «rabbi-eliezer-b-hyrcanus» l False ↔ l) := by
  unfold useful at *
  grind

theorem divergence (l a : Prop) : ¬(useful «rabbi-eliezer-b-hyrcanus» l a ↔ l) ↔ a ∧ ¬l := by
  unfold useful at *
  grind

end Talmud.CamelThorns
