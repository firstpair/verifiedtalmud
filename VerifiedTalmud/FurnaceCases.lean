import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 2:2:1–2.
MODEL: Compare liability after an upper-floor installation. Keep overhead
space and insulation in their respective units. Distinguish a general
objection to continuous smoke from a claim for actual loss.
-/

namespace Talmud.FurnaceCases
open Catalog

inductive Appliance | oven | stove

def minimum : Appliance → Nat | .oven => 3 | .stove => 1

def award (speaker : Person) (a : Appliance) (insulation loss : Nat) : Nat :=
  if speaker = «shimon-bar-yochai» ∧ minimum a ≤ insulation then 0 else loss

theorem disputedAmount (a : Appliance) (i d : Nat) :
    award «shimon-bar-yochai» a i d < d ↔ 0 < d ∧ minimum a ≤ i := by
  simp only [award, true_and]
  split <;> omega

theorem switch (i d : Nat) :
    award «shimon-bar-yochai» .stove i d < award «shimon-bar-yochai» .oven i d ↔
      1 ≤ i ∧ i ≤ 2 ∧ 0 < d := by
  simp [award,minimum]
  split <;> split <;> omega

theorem conversion (i d : Nat) :
    award «shimon-bar-yochai» .oven (i+2) d =
    award «shimon-bar-yochai» .stove i d := by
  simp [award,minimum]

theorem leastAddition (a : Appliance) (i k d : Nat) (hd : 0 < d) :
    award «shimon-bar-yochai» a (i+k) d = 0 ↔ minimum a - i ≤ k := by
  simp only [award, true_and]
  split <;> omega

/-- Treat continuity as an independent input. No frequency threshold
    is given. The history of use is not an additional ground. -/
def sustained (judge neighbor : Person) (continuous : Bool) : Prop :=
  judge = «rebbi-nasa» ∧ neighbor = «rebbi-ilfay» ∧ continuous = true

theorem noDurationProxy (cutoff : Nat) :
    ¬ (∀ (n : Nat) (c : Bool), cutoff ≤ n → sustained «rebbi-nasa» «rebbi-ilfay» c) := by
  intro h
  exact Bool.false_ne_true (h cutoff false (Nat.le_refl _)).2.2

theorem independent (d : Nat) (hd : 0 < d) :
    ∃ i c, sustained «rebbi-nasa» «rebbi-ilfay» c ∧
      award «shimon-bar-yochai» .oven i d = 0 ∧
      award «shimon-bar-yochai» .stove (i-3) d > 0 := by
  exact ⟨3,true,⟨rfl,rfl,rfl⟩,rfl,hd⟩

end Talmud.FurnaceCases
