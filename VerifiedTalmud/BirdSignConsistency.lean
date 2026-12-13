import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 65a:3. Rabban Gamliel presents a predation sign and a combination of three positive signs.
MODEL: Require one consistent binary classification compatible with both implications. Do not assume the signs exhaustive.
-/
namespace Talmud.BirdSignConsistency
open Catalog

def test (v : Person) (d p z k c : Prop) := v=«rabban-gamliel» ∧ ((d → ¬c) ∧ (p ∧ z ∧ k → c))

theorem criterion (d p z k : Prop) :
    (∃ c, test «rabban-gamliel» d p z k c) ↔ (d → ¬(p ∧ z ∧ k)) := by
  constructor
  · rintro ⟨c,h⟩
    simp [test] at h
    grind
  · intro h
    exact ⟨p ∧ z ∧ k, by simp [test] <;> grind⟩

theorem boundary (d p z k : Prop) :
    test «rabban-gamliel» d p z k True ∧ test «rabban-gamliel» d p z k False ↔ ¬d ∧ ¬(p ∧ z ∧ k) := by
  simp [test] at * <;> grind

end Talmud.BirdSignConsistency
