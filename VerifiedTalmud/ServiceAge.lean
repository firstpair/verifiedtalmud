import VerifiedTalmud.Catalog

namespace Talmud.ServiceAge
open Catalog
set_option autoImplicit false

def threshold (p : Person) (n : Nat) (m a : Prop) := p=«rabi» ∧ ((a ↔ m ∧ 20≤n))

theorem gap (n : Nat) (m a : Prop) (h : threshold «rabi» n m a) : (m ∧ ¬a) ↔ m ∧ n<20 := by
  unfold threshold at *
  grind

theorem onset (n : Nat) (m : Prop) (h : threshold «rabi» n m False) (k : threshold «rabi» (n+1) m True) : n=19 ∧ m := by
  unfold threshold at *
  grind

end Talmud.ServiceAge
