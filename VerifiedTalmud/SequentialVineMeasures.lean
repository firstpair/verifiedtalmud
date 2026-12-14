import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 37b:16-17. Rav Ashi’s question about Rabbi Akiva elicits a distinction between simultaneous and successive combinations.
MODEL: Take two positive subthreshold measures in the relevant interval. The first is prohibited. Flags mark whether the second is prohibited and whether both are simultaneous. Model the reply without identifying which Rav Kahana.
-/
namespace Talmud.SequentialVineMeasures
open Catalog

def test (v w : Person) (p s : Prop) (a b t : Nat) := v=«rav-ashi» ∧ w=«rabbi-akiva» ∧ (0<a ∧ 0<b ∧ a<t ∧ b<t ∧ t≤a+b ∧ (p ∨ s))

theorem criterion (a b t : Nat) (h : test «rav-ashi» «rabbi-akiva» False True a b t) :
    test «rav-ashi» «rabbi-akiva» True False a b t ∧ ¬test «rav-ashi» «rabbi-akiva» False False a b t := by
  simp [test,«rav-ashi»,«rabbi-akiva»] at * <;> grind

theorem boundary (a b t : Nat) (h : 0<a) (k : a<t) :
    test «rav-ashi» «rabbi-akiva» True False a b t ↔ t-a≤b ∧ b<t := by
  simp [test,«rav-ashi»,«rabbi-akiva»] at * <;> grind

end Talmud.SequentialVineMeasures
