import VerifiedTalmud.Catalog

namespace Talmud.MeritInference
open Catalog

/- SOURCE: Jerusalem Makkot 3:12:1.
MODELING: Restrict attention to abstention. Credit at index zero is personal, positive indices stand for later generations. No arithmetic on reward. A separate conditional proof distinguishes a hypothetical propagation principle from the textual argument from easier abstention. -/

def claim (p : Person) (credit : Nat → Prop) :=
  (p = «shimon-bar-yochai» ∧ credit 0) ∨
  (p = «rabbi-shimon-b-rabbi» ∧ ∀ i, credit i)

theorem descends {c} (h : claim «rabbi-shimon-b-rabbi» c) (k : Nat) :
    claim «shimon-bar-yochai» (fun i => c (i+k)) := by
  rcases h with h | h
  · exact absurd h.1 (by decide)
  · exact Or.inl ⟨rfl, h.2 _⟩

theorem extraPremise :
    ∃ c, claim «shimon-bar-yochai» c ∧ ¬ claim «rabbi-shimon-b-rabbi» c := by
  refine ⟨fun i => i = 0, Or.inl ⟨rfl, rfl⟩, ?_⟩
  rintro (h | h)
  · exact absurd h.1 (by decide)
  · exact Nat.one_ne_zero (h.2 1)


theorem inheritanceBridge (c : Nat → Prop) (h : claim «shimon-bar-yochai» c) :
    claim «rabbi-shimon-b-rabbi» c ↔ ∀ i, c i → c (i+1) := by
  constructor
  · rintro (a | b) i _
    · exact absurd a.1 (by decide)
    · exact b.2 _
  · intro e
    refine Or.inr ⟨rfl,?_⟩
    intro i
    induction i with
    | zero =>
      rcases h with a | b
      · exact a.2
      · exact b.2 0
    | succ i ih => exact e i ih

end Talmud.MeritInference
