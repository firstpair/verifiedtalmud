import VerifiedTalmud.Catalog

namespace Talmud.FoundlingProof
open Catalog
set_option autoImplicit false

def evidence (p : Person) (c : Prop) (n : Nat) := p=«rav» ∧ ((c ∧ 2≤n) ∨ (¬c ∧ 1≤n))

theorem difference (n : Nat) : (evidence «rav» False n ∧ ¬evidence «rav» True n) ↔ n=1 := by
  unfold evidence at *
  grind

theorem parents (c : Prop) (n : Nat) (h : evidence «rav» c n) : evidence «rav» True (n+1) ∧ (¬evidence «rav» True n → ¬c) := by
  unfold evidence at *
  grind

end Talmud.FoundlingProof
