import VerifiedTalmud.Catalog

namespace Talmud.SimultaneousHeaps
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 3:3:7.
MODELING: Count the amount under the particular mixture restriction for a simultaneous designation on two heaps, following the English rendering of both heaps. No other cause of prohibition is counted. -/

def john (p : Person) (left : Nat) (right : Nat) (restricted : Nat) := p=«rabbi-yochanan-b-napacha» ∧ restricted=left+right

def lakish (p : Person) (restricted : Nat) := p=«rabbi-shimon-b-lakish» ∧ restricted=0

theorem equalOutcomeCriterion (left : Nat) (right : Nat) (restricted : Nat) : john «rabbi-yochanan-b-napacha» left right restricted → (lakish «rabbi-shimon-b-lakish» restricted ↔ left=0 ∧ right=0) := by
  unfold john lakish at *
  grind

theorem entireSecondHeapMatters (left : Nat) (right : Nat) (restricted : Nat) : 0<left → 0<right → john «rabbi-yochanan-b-napacha» left right restricted ∨ lakish «rabbi-shimon-b-lakish» restricted → restricted≠left ∧ restricted≠right := by
  unfold john lakish at *
  grind

end Talmud.SimultaneousHeaps
