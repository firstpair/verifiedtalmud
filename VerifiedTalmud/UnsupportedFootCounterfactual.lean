import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 24a:5. Rabbi Eliezer tests service standing with one foot supported by an object by removing that support.
MODEL: Represent ability to stand and serve by a minimum load threshold and the unaided and supplementary capacities. Assume positive demand and additive support for comparison.
-/
namespace Talmud.UnsupportedFootCounterfactual
open Catalog

def test (v : Person) (f s d : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (0<d ∧ d≤f ∧ d≤f+s)

theorem criterion (f s d : Nat) (q : 0<d) :
    ¬test «rabbi-eliezer-b-hyrcanus» f s d ∧ d≤f+s ↔ f<d ∧ d-f≤s := by
  simp [test] at * <;> grind

theorem boundary (f s d x : Nat) :
    test «rabbi-eliezer-b-hyrcanus» f s d ∧ ¬test «rabbi-eliezer-b-hyrcanus» (f-x) (s+x) d ↔ 0<d ∧ d≤f ∧ f-d<x := by
  simp [test] at * <;> grind

end Talmud.UnsupportedFootCounterfactual
