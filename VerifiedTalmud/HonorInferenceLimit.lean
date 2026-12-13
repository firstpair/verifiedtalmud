import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 57b:19. The reply contrasts imperial honor with the greater claim of divine honor.
MODEL: Model a monotone standard of deference on an ordered scale, without identifying the unnamed emperor or endorsing any coercion.
-/
namespace Talmud.HonorInferenceLimit
open Catalog

def test (r d t : Nat) := r≤d ∧ t≤r

theorem criterion (r d t : Nat) (h : test r d t) :
    t≤d ∧ (t=d → r=d) := by
  simp [test] at * <;> grind

theorem boundary (r d t : Nat) (h : r<d) :
    t≤d ∧ ¬test r d t ↔ r<t ∧ t≤d := by
  simp [test] at * <;> grind

end Talmud.HonorInferenceLimit
