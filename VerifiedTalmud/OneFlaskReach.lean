import VerifiedTalmud.Catalog

namespace Talmud.OneFlaskReach
open Catalog
set_option autoImplicit false

def flask (p : Person) (w s : Nat) := p=«rabbi-akiva» ∧ (0<s ∧ s≤w ∧ w<2*s)

theorem share (w s a b : Nat) (h : flask «rabbi-akiva» w s) (t : a+b≤w) (j : s≤a) : b<s ∧ b<a := by
  unfold flask at *
  grind

theorem equal (w s k : Nat) (h : flask «rabbi-akiva» w s) (t : 2*k≤w) : k<s ∧ s≤w ∧ w-s<s := by
  unfold flask at *
  grind

end Talmud.OneFlaskReach
