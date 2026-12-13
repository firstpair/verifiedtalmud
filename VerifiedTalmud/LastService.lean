import VerifiedTalmud.Catalog

namespace Talmud.LastService
open Catalog
set_option autoImplicit false

def timing (p : Person) (o t a i l : Nat) := p=«rava» ∧ (o<t ∧ t<a ∧ a<i ∧ i<l)

theorem span (o t a i l : Nat) (x : timing «rava» o t a i l) : o+4≤l ∧ t+2≤i := by
  unfold timing at *
  grind

theorem exceptional (o t a i l : Nat) (x : timing «rava» o t a i l) : ¬ timing «rava» a t a i l ∧ ¬(a<t) := by
  unfold timing at *
  grind

end Talmud.LastService
