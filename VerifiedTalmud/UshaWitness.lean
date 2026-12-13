import VerifiedTalmud.Catalog
/-! 22b:1–5. Pap̄pa requires a pair. Two explanations of Nehorai’s trip differ on the second witness’s location. Count the witnesses for this testimony, excluding the separate report of a month already sanctified. -/
namespace Talmud.UshaWitness
open Catalog

def account (p : Person) (travel localCount : Nat) :=
  p = «rabbi-nehorai» ∧ ((travel = 2 ∧ localCount = 0) ∨ (travel = 1 ∧ localCount = 1))
def ashi (p : Person) (travel localCount : Nat) := p = «rav-ashi» ∧ localCount = 1 ∧ travel = 1
def enough (p : Person) (n : Nat) := p = «rav-pappa» ∧ 2 ≤ n
theorem pair (t u : Nat) (h : account «rabbi-nehorai» t u) : enough «rav-pappa» (t+u) ∧ t+u = 2 := by
  have := h.2; unfold enough; exact ⟨⟨rfl,by omega⟩,by omega⟩
theorem location (t u : Nat) (h : account «rabbi-nehorai» t u) : ashi «rav-ashi» t u ↔ t = 1 := by
  have := h.2; simp [ashi]; omega
theorem travelAlone : ∃ t u, account «rabbi-nehorai» t u ∧ ¬enough «rav-pappa» t ∧ enough «rav-pappa» (t+u) :=
  ⟨1,1,⟨rfl, .inr ⟨rfl,rfl⟩⟩,by unfold enough; decide,⟨rfl,by decide⟩⟩

end Talmud.UshaWitness
