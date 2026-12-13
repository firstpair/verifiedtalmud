import VerifiedTalmud.Catalog

namespace Talmud.NaziriteSequence
open Catalog
set_option autoImplicit false

def wine (p : Person) (k n : Nat) (s r : Prop) := p=«shimon-bar-yochai» ∧ (k≤n ∧ 0<n ∧ (s ↔ 1≤k) ∧ (r ↔ k=n))

theorem window (k n : Nat) (s r : Prop) (x : wine «shimon-bar-yochai» k n s r) : (¬(s ↔ r) ↔ 0<k ∧ k<n) ∧ (r → s) := by
  unfold wine at *
  grind

theorem nextAct (k n : Nat) (s r : Prop) (x : wine «shimon-bar-yochai» k n s r) (h : ¬r) : wine «shimon-bar-yochai» (k+1) n True (k+1=n) ∧ (k+1<n → ¬wine «shimon-bar-yochai» (k+1) n True True) := by
  unfold wine at *
  grind

end Talmud.NaziriteSequence
