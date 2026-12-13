import VerifiedTalmud.Catalog

namespace Talmud.PublicLibations
open Catalog
set_option autoImplicit false

def cost (p : Person) (a b : Nat) (x y : Prop) := p=«shimon-bar-yochai» ∧ ((x → a=0) ∧ (¬x → a=1) ∧ (y → b=0) ∧ (¬y → b=1))

theorem single (a b : Nat) (x y : Prop) (h : cost «shimon-bar-yochai» a b x y) : (a+b=1 ↔ ¬(x ↔ y)) := by
  unfold cost at *
  by_cases u : x <;> by_cases v : y <;> simp_all <;> omega

theorem total (a b : Nat) (x y : Prop) (h : cost «shimon-bar-yochai» a b x y) : a+b≤2 ∧ (a+b=0 ↔ x ∧ y) ∧ (2≤a+b ↔ ¬x ∧ ¬y) := by
  unfold cost at *
  by_cases u : x <;> by_cases v : y <;> simp_all <;> omega

end Talmud.PublicLibations
