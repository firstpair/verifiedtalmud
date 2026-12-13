import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 16a:19. The reply to Job invokes a distinct channel for each drop as an analogy against confusion.
MODEL: Test injectivity on a finite initial segment of drop indices. The homily’s further analogy is not a consequence of arithmetic.
-/
namespace Talmud.JobRainChannels
open Catalog

def test (v : Person) (n : Nat) (channel : Nat → Nat) := v=«job-of-uz» ∧ ∀ i j, i<n → j<n → channel i=channel j → i=j

theorem criterion (n : Nat) (c : Nat → Nat) :
    test «job-of-uz» (n+1) c ↔ test «job-of-uz» n c ∧ ∀ i, i<n → c i≠c n := by
  simp [test] <;> grind

theorem boundary (m n : Nat) (c : Nat → Nat) (h : test «job-of-uz» n c) (q : m≤n) :
    test «job-of-uz» m c := by
  simp [test] at * <;> grind

end Talmud.JobRainChannels
