import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Niddah 2:7:7. Isaac bar Jonathan asks about an earlier appearance. Rav Huna cites Rav’s insistence on what is presented.
MODEL: Abstract a comparison of a reported earlier value with a presented value by an arbitrary positive cutoff. No diagnostic rule is inferred.
-/
namespace Talmud.PresentEvidence
open Catalog

def test (v : Person) (seen reported cutoff : Nat) := (v=«isaac-b-jonathan» ∧ seen<reported ∧ cutoff≤reported) ∨ (v=«rav-huna» ∧ cutoff≤seen)

theorem criterion (s r k : Nat) :
    test «isaac-b-jonathan» s r k ∧ ¬test «rav-huna» s r k ↔ s<k ∧ k≤r := by
  simp [test,«isaac-b-jonathan»,«rav-huna»] at * <;> grind

theorem boundary (s r : Nat) :
    (∃ k, test «isaac-b-jonathan» s r k ∧ ¬test «rav-huna» s r k) ↔ s<r := by
  constructor
  · rintro ⟨k,h⟩
    rw [criterion] at h
    omega
  · intro h
    exact ⟨r,(criterion s r r).2 (by omega)⟩

end Talmud.PresentEvidence
