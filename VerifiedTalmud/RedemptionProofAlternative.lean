import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 33b:1-3. The apparent proof about redemption for animal feed is answered by distinguishing the case of prior slaughter with a dispute involving Rabbi Meir.
MODEL: Compare which route could explain the baraita’s redemption. Following Rabbi Meir excludes the proposed slaughter exception. Model feed eligibility only as a proposed premise.
-/
namespace Talmud.RedemptionProofAlternative
open Catalog

def test (v : Person) (s f m : Prop) := v=«rabbi-meir» ∧ ((s ∧ ¬m ∨ ¬s ∧ f))

theorem criterion (f m : Prop) :
    (test «rabbi-meir» True f m ∨ test «rabbi-meir» False f m) ↔ ¬m ∨ f := by
  simp [test] at * <;> grind

theorem boundary (s f : Prop) (h : test «rabbi-meir» s f False) (q : ¬f) :
    s ∧ ¬test «rabbi-meir» s f True := by
  simp [test] at * <;> grind

end Talmud.RedemptionProofAlternative
