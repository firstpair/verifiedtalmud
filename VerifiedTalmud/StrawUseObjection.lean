import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 4:1:3. Rabbi Yudan’s straw question is distinguished by both the beneficiary and the intended use.
MODEL: Test applicability of the feeding precedent alone rather than settling the fuel case.
-/
namespace Talmud.StrawUseObjection
open Catalog

def test (v : Person) (a f : Prop) := v=«rabbi-yudan» ∧ (a ∧ f)

theorem criterion (a f : Prop) :
    ¬test «rabbi-yudan» a f ∧ a ↔ a ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (a f : Prop) :
    ¬test «rabbi-yudan» True f ∧ ¬test «rabbi-yudan» a True ↔ ¬a ∧ ¬f := by
  simp [test] at * <;> grind

end Talmud.StrawUseObjection
