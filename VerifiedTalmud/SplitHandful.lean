import VerifiedTalmud.Catalog

namespace Talmud.SplitHandful
open Catalog
set_option autoImplicit false

def split (p : Person) (a b n : Nat) := p=«rava» ∧ (a+b=n ∧ (n≤a ∨ n≤b))

theorem failure (a b n : Nat) (x : a+b=n) : ¬ split «rava» a b n ↔ 0<a ∧ 0<b := by
  unfold split at *
  grind

theorem restore (a b n k : Nat) (x : a+b=n) (h : k≤b) (s : 0<a) : split «rava» (a+k) (b-k) n ↔ k=b := by
  unfold split at *
  grind

end Talmud.SplitHandful
