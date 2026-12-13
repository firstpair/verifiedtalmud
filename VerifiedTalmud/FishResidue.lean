import VerifiedTalmud.Catalog

namespace Talmud.FishResidue
open Catalog
set_option autoImplicit false

def brine (p : Person) (i v a : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((i → v) ∧ (a → i))

theorem reading (i v a : Prop) (x : brine «rabbi-eliezer-b-hyrcanus» i v a) (h : ¬v) : ¬i ∧ ¬a := by
  unfold brine at *
  grind

theorem contrast (i v : Prop) : (brine «rabbi-eliezer-b-hyrcanus» i v False ∧ (v → i)) ↔ (i ↔ v) := by
  unfold brine at *
  grind

end Talmud.FishResidue
