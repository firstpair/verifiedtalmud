import VerifiedTalmud.Catalog

namespace Talmud.DuplicatedMajority
open Catalog
set_option autoImplicit false

def threshold (p : Person) (n t : Nat) (a : Prop) := p=«rav-hoshaya» ∧ (0<t ∧ n≤t ∧ (a ↔ t<2*n))

theorem sacred (n t : Nat) (a : Prop) (h : threshold «rav-hoshaya» n t a) : (a ∧ n≠t ↔ t<2*n ∧ n<t) := by
  unfold threshold at *
  grind

theorem ordinary (n t : Nat) (a : Prop) (h : threshold «rav-hoshaya» n t a) : (t≤2*n ∧ ¬a ↔ t=2*n) ∧ (t % 2=1 → (a ↔ t≤2*n)) := by
  unfold threshold at *
  grind

end Talmud.DuplicatedMajority
