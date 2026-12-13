import VerifiedTalmud.Catalog

namespace Talmud.FestivalGiftDelay
open Catalog
set_option autoImplicit false

def ready (p : Person) (f t e : Nat) := p=«rav-pappa» ∧ f+t≤e

theorem both (f t u e : Nat) : (ready «rav-pappa» f t e ∧ ready «rav-pappa» f u e) ↔ ready «rav-pappa» f (max t u) e := by
  unfold ready
  simp
  omega

theorem cross (f t e : Nat) (h : f≤e) : (¬ready «rav-pappa» f t e ∧ ready «rav-pappa» f t (e+1)) ↔ t=e+1-f := by
  unfold ready at *
  grind

end Talmud.FestivalGiftDelay
