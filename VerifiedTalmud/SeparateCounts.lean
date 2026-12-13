import VerifiedTalmud.Catalog

namespace Talmud.SeparateCounts
open Catalog

/- SOURCE: Yevamot 55a:16–18.
MODELING: Yohanan counts distinct violations separately despite one period of unawareness. Group distinct cases into two disjoint classes and compare a single combined count. -/

def separateCounts (p : Person) (a : Nat) (b : Nat) (total : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (total=a+b)

theorem criterion (a : Nat) (b : Nat) (total : Nat) (h : separateCounts «rabbi-yochanan-b-napacha» a b total) (u : 0<a) (v : 0<b) : 1<total := by
  unfold separateCounts at *
  grind

theorem consequence (a : Nat) (b : Nat) (total : Nat) (h : separateCounts «rabbi-yochanan-b-napacha» a b total) : total=1 ↔ (a=1 ∧ b=0) ∨ (a=0 ∧ b=1) := by
  unfold separateCounts at *
  grind

end Talmud.SeparateCounts
