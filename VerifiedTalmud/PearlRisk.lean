import VerifiedTalmud.Catalog
/-! 2:1:2. ANALOGY The stated reason concerns possible depreciation. The comparison to pearls is the continuation’s application of the account of implements. -/
namespace Talmud.PearlRisk
open Catalog

def exposed (p : Person) (principal : Nat) (values : Nat → Nat) :=
  p = «rabbi-shmuel-b-yitzhak» ∧ ∃ t, values t < principal

theorem carry (cost : Nat) (tools pearl : Nat → Nat)
    (h : exposed «rabbi-shmuel-b-yitzhak» cost tools) (le : ∀ t, pearl t ≤ tools t) :
    exposed «rabbi-shmuel-b-yitzhak» cost pearl := by
  obtain ⟨_,t,ht⟩ := h
  exact ⟨rfl,t,Nat.lt_of_le_of_lt (le t) ht⟩

theorem safe (cost : Nat) (v : Nat → Nat) :
    ¬exposed «rabbi-shmuel-b-yitzhak» cost v ↔ ∀ t, cost ≤ v t := by
  simp [exposed]

end Talmud.PearlRisk
