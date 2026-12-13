import VerifiedTalmud.Catalog

namespace Talmud.CrimsonInventory
open Catalog

/- SOURCE: Yoma 41b:21.
MODELING: Use the translation’s equivalents of ten, eight and two zuz. Record Yohanan’s unassigned multiset before Ravin supplies any mapping. -/

def inventory (p : Person) (a : Nat) (b : Nat) (c : Nat) := p=«rabbi-yochanan-b-napacha» ∧ ((a=2 ∨ a=8 ∨ a=10) ∧ (b=2 ∨ b=8 ∨ b=10) ∧ (c=2 ∨ c=8 ∨ c=10) ∧ a≠b ∧ b≠c ∧ a≠c)

theorem criterion (a : Nat) (b : Nat) (c : Nat) (h : inventory «rabbi-yochanan-b-napacha» a b c) : a+b+c=20 := by
  unfold inventory at *
  grind

theorem consequence (a : Nat) (b : Nat) (c : Nat) (h : inventory «rabbi-yochanan-b-napacha» a b c) (x : Nat) (k : inventory «rabbi-yochanan-b-napacha» a b x) : x=c ∧ (c=a+b ↔ c=10) := by
  unfold inventory at *
  grind

end Talmud.CrimsonInventory
