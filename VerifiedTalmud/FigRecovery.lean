import VerifiedTalmud.Catalog

namespace Talmud.FigRecovery
open Catalog
set_option autoImplicit false

def recovery (e f : Nat) (o : Prop) := (0<e ∧ f=0 ∧ o)

theorem oneFig (e f : Nat) (o : Prop) : (recovery e f o ∧ ¬ recovery e (f+1) o) ↔ 0<e ∧ f=0 ∧ o := by
  unfold recovery at *
  grind

theorem outlay (e f k : Nat) (o : Prop) (h : 0<e) : (recovery (e+k) f o ↔ recovery e f o) ∧ (¬ recovery (e+k) f o ↔ 0<f ∨ ¬o) := by
  unfold recovery at *
  grind

end Talmud.FigRecovery
