import VerifiedTalmud.Catalog

namespace Talmud.RepeatedTransport
open Catalog
set_option autoImplicit false

def fit (p : Person) (f s : Prop) := p=«rav-shimi-b-ashi» ∧ ¬(f ↔ s)

theorem swap (f s : Prop) (x : fit «rav-shimi-b-ashi» f s) : fit «rav-shimi-b-ashi» (¬f) (¬s) ∧ ¬fit «rav-shimi-b-ashi» f (¬s) := by
  unfold fit at *
  grind

theorem infer (f s : Prop) (h : fit «rav-shimi-b-ashi» f s) : (f → ¬s) ∧ (¬f → s) ∧ ¬fit «rav-shimi-b-ashi» (¬f) s := by
  unfold fit at *
  grind

end Talmud.RepeatedTransport
