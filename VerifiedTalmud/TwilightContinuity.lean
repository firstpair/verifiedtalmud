import VerifiedTalmud.Catalog

namespace Talmud.TwilightContinuity
open Catalog
set_option autoImplicit false

def test (p : Person) (e j r a b : Prop) := p=«rava» ∧ ((a ↔ e) ∧ (b ↔ e ∧ j) ∧ (r → ¬e))

theorem contrast (e j r a b : Prop) (x : test «rava» e j r a b) : (a ∧ ¬b ↔ e ∧ ¬j) ∧ (b → a) := by
  unfold test at *
  grind

theorem withdrawal (e j r a b : Prop) (x : test «rava» e j r a b) (h : r) : ¬a ∧ ¬b ∧ ¬(a ∧ ¬j) := by
  unfold test at *
  grind

end Talmud.TwilightContinuity
