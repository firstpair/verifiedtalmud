import VerifiedTalmud.Catalog

namespace Talmud.ImmediateAfterPassover
open Catalog
set_option autoImplicit false

def wait (p : Person) (e t : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (e≤t)

theorem boundary (e t : Nat) (x : wait «rabbi-eliezer-b-hyrcanus» e t) : wait «rabbi-eliezer-b-hyrcanus» e e ∧ ((wait «rabbi-eliezer-b-hyrcanus» t e ↔ e=t) ∧ (¬wait «rabbi-eliezer-b-hyrcanus» t e ↔ e<t)) := by
  unfold wait at *
  grind

theorem positive (e d : Nat) (k : 0<d) : wait «rabbi-eliezer-b-hyrcanus» e e ∧ ¬wait «rabbi-eliezer-b-hyrcanus» (e+d) e ∧ wait «rabbi-eliezer-b-hyrcanus» e (e+d) := by
  unfold wait at *
  grind

end Talmud.ImmediateAfterPassover
