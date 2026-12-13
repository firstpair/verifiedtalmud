import VerifiedTalmud.Catalog

namespace Talmud.DynastyParsing
open Catalog
set_option autoImplicit false

def dynasties (p : Person) (a b c : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (2≤a ∧ 2≤b ∧ 2≤c ∧ 1+a+b+c=7)

theorem force (a b c : Nat) (h : dynasties «rabbi-yehoshua-b-levi» a b c) : a=2 ∧ b=2 ∧ c=2 := by
  unfold dynasties at *
  grind

theorem short (a b : Nat) (x : a=2) (y : b=2) : 1+a+b<7 ∧ ∀ c : Nat, dynasties «rabbi-yehoshua-b-levi» a b c ↔ c=7-(1+a+b) := by
  unfold dynasties at *
  grind

end Talmud.DynastyParsing
