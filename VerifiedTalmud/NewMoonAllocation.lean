import VerifiedTalmud.Catalog

namespace Talmud.NewMoonAllocation
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 4:1:30.
MODELING: Compare the weekday readings with the Sabbath objection. A fourth reader being added because of New Moon is tested separately from the allocation of those four readings. -/

def haifa (p : Person) (moon : Nat) (lights : Nat) := p=«rebbi-eudaimon-from-haifa» ∧ moon=1 ∧ lights=3

def firstPlan (moon : Nat) (lights : Nat) := moon=3 ∧ lights=1

def ledger (moon : Nat) (lights : Nat) (total : Nat) := moon+lights=total

theorem whatTheTotalMisses (moon : Nat) (lights : Nat) (total : Nat) : ledger moon lights total → (haifa «rebbi-eudaimon-from-haifa» moon lights ∨ firstPlan moon lights) → total=4 ∧ (lights<moon ↔ firstPlan moon lights) := by
  unfold haifa firstPlan ledger at *
  grind

theorem sabbathDeficit (moon : Nat) (lights : Nat) : haifa «rebbi-eudaimon-from-haifa» moon lights ∨ firstPlan moon lights → 7-(moon+lights)=3 ∧ ¬ledger moon lights 7 := by
  unfold haifa firstPlan ledger at *
  grind

end Talmud.NewMoonAllocation
