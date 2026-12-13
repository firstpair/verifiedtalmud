import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 3b:4. Rabbi Elazar validates an unsigned document on witnessed delivery.
MODEL: Test that route alone, with two qualified observers as in the English gloss. No claim that other paths are invalid.
-/
namespace Talmud.ObserverIndependence
open Catalog

def test (v : Person) (witnesses : Nat) := v=«rabbi-elazar-b-shamua» ∧ witnesses≥2

theorem loss (w k : Nat)  :
    ¬test «rabbi-elazar-b-shamua» (w-k) ↔ w≤k+1 := by
  simp [test] at * <;> omega

theorem combine (a b : Nat) (h : ¬test «rabbi-elazar-b-shamua» a) (k : ¬test «rabbi-elazar-b-shamua» b) :
    test «rabbi-elazar-b-shamua» (a+b) ↔ a=1 ∧ b=1 := by
  simp [test] at * <;> omega

end Talmud.ObserverIndependence
