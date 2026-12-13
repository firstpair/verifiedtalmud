import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 5:6:1. Rabbi Akiva distinguishes three growth stages after seed blows forward.
MODEL: Model the specified response by stage codes one for herbs, two for ears, three for grain. Backward drift is outside these interventions.
-/
namespace Talmud.VineyardWindStage
open Catalog

def test (v : Person) (f : Prop) (s a : Nat) := v=«rabbi-akiva» ∧ (f ∧ 1≤s ∧ s≤3 ∧ a=s)

theorem criterion (f : Prop) (s a b : Nat) (h : test «rabbi-akiva» f s a) (k : test «rabbi-akiva» f s b) :
    a=b ∧ ¬test «rabbi-akiva» False s a := by
  simp [test] at * <;> grind

theorem boundary (f : Prop) (s t a : Nat) (h : test «rabbi-akiva» f s a) (k : s<t) (q : t≤3) :
    test «rabbi-akiva» f t (a+(t-s)) ∧ ¬test «rabbi-akiva» f t a := by
  simp [test] at * <;> grind

end Talmud.VineyardWindStage
