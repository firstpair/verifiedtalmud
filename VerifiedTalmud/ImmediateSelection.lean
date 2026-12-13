import VerifiedTalmud.Catalog

namespace Talmud.ImmediateSelection
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 1:10:3.
MODELING: Model the immediate-eating answer explicitly offered to the objection. Use discrete serving times with consumption in the same tick. This tests one proposed reconciliation, not the full rules of selection or liability. -/

def immediate (via source : Person) (serve eat : Nat → Nat) :=
  via = «rebbi-abun-b-rebbi-hiyya» ∧ source = «rabbi-shmuel-b-yitzhak» ∧
    ∀ i, eat i = serve i

theorem gap (s e : Nat → Nat) (ord : ∀ i, s i ≤ e i) :
    ¬ immediate «rebbi-abun-b-rebbi-hiyya» «rabbi-shmuel-b-yitzhak» s e ↔
      ∃ i, s i < e i := by
  simp [immediate]
  <;> grind

theorem batch (s : Nat → Nat) (endTime : Nat) :
    immediate «rebbi-abun-b-rebbi-hiyya» «rabbi-shmuel-b-yitzhak» s (fun _ => endTime) ↔
      ∀ i, s i = endTime := by
  simp [immediate,eq_comm]

theorem distinct (s : Nat → Nat) (a b : Nat) (h : s a < s b) (endTime : Nat) :
    immediate «rebbi-abun-b-rebbi-hiyya» «rabbi-shmuel-b-yitzhak» s s ∧
    ¬ immediate «rebbi-abun-b-rebbi-hiyya» «rabbi-shmuel-b-yitzhak» s (fun _ => endTime) := by
  refine ⟨⟨rfl,rfl,fun _ => rfl⟩,?_⟩
  rw [batch]
  intro all
  have x := all a
  have y := all b
  omega

end Talmud.ImmediateSelection
