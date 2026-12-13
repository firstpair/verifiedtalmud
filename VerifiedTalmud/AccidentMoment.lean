import VerifiedTalmud.Catalog

namespace Talmud.AccidentMoment
open Catalog
set_option autoImplicit false

def prior (p : Person) (f t l : Nat) := p=«rav-pappa» ∧ f≤t ∧ t<l

theorem separate (f t l : Nat) (h : prior «rav-pappa» f t l) : f<l ∧ ¬prior «rav-pappa» f l l := by
  unfold prior at *
  grind

theorem window (f t l k : Nat) (a : prior «rav-pappa» f t l) : prior «rav-pappa» f (t+k) l ↔ k<l-t := by
  unfold prior at *
  grind

end Talmud.AccidentMoment
