import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 48b:2. Rabbi Ami and his colleague do not protest what they see in Tiberias.
MODEL: Probe the inference from silence to acceptance. Let r mean the observer reliably objects to a disqualifying case, d disqualification and o an actual objection. Make the reliability bridge explicit.
-/
namespace Talmud.MarketSilencePremise
open Catalog

def test (v : Person) (r d o : Prop) := v=«rabbi-ammi» ∧ ((r ∧ d → o))

theorem criterion (r d : Prop) :
    (test «rabbi-ammi» r d False ∧ d ↔ ¬r ∧ d) := by
  simp [test] at * <;> grind

theorem boundary (r d : Prop) (h : test «rabbi-ammi» r d False) :
    (test «rabbi-ammi» r (¬d) False ↔ ¬r) ∧ (r → ¬d) := by
  simp [test] at * <;> grind

end Talmud.MarketSilencePremise
