import VerifiedTalmud.Catalog

namespace Talmud.CongealedLayer
open Catalog
set_option autoImplicit false

def reading (p : Person) (a c r : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((a ∧ c ∧ ¬r) ∨ (¬a ∧ ¬c ∧ r))

theorem diagnose (a c r : Prop) (x : reading «rabbi-eliezer-b-hyrcanus» a c r) : (a ↔ c) ∧ (r ↔ ¬c) := by
  unfold reading at *
  grind

theorem hybrid (a c r : Prop) (x : reading «rabbi-eliezer-b-hyrcanus» a c r) : ¬reading «rabbi-eliezer-b-hyrcanus» a c (¬r) ∧ reading «rabbi-eliezer-b-hyrcanus» (¬a) (¬c) (¬r) := by
  unfold reading at *
  grind

end Talmud.CongealedLayer
