import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Niddah 3:2:3. Judah ben Nekosa requires the water to remain lukewarm for the entire period.
MODEL: Represent a day as 24 consecutive slots with a predicate that must hold throughout each slot. A formal account of historical ritual classification only.
-/
namespace Talmud.SoakingInterval
open Catalog

def valid (v : Person) (ok : Nat → Prop) (start : Nat) :=
  v = «rabbi-yehuda-b-nekosa» ∧ ∀ i, start ≤ i → i < start+24 → ok i

theorem advance (p : Nat → Prop) (s : Nat) (h : valid «rabbi-yehuda-b-nekosa» p s) :
    valid «rabbi-yehuda-b-nekosa» p (s+1) ↔ p (s+24) := by
  constructor
  · exact fun k => k.2 _ (by omega) (by omega)
  · intro k
    refine ⟨rfl,fun i a b => ?_⟩
    by_cases e : i = s+24
    · exact e ▸ k
    · exact h.2 i (by omega) (by omega)

theorem disruption (s i : Nat) :
    ¬ valid «rabbi-yehuda-b-nekosa» (fun t => t ≠ i) s ↔ s ≤ i ∧ i < s+24 := by
  constructor
  · intro bad
    by_cases h : s ≤ i ∧ i < s+24
    · exact h
    · exact False.elim (bad ⟨rfl,fun j a b => by omega⟩)
  · exact fun h k => k.2 i h.1 h.2 rfl

theorem endpoints (s : Nat) :
    ∃ p : Nat → Prop, p s ∧ p (s+23) ∧ ¬ valid «rabbi-yehuda-b-nekosa» p s := by
  refine ⟨fun i => i ≠ s+1,by omega,by omega,?_⟩
  exact (disruption _ _).mpr (by omega)

end Talmud.SoakingInterval
