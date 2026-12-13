import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 59b:6-7. The ruling rejects Rav Ahai’s prohibition yet preserves a caution honoring him.
MODEL: Let p mean legal permission, h presence of Rav Ahai, r observance of the caution, and e eating. Follow the English reading of the caution as refraining in his presence. Permission does not compel consumption.
-/
namespace Talmud.KarkozRespectDistinction
open Catalog

def test (v : Person) (p h r e : Prop) := v=«rav-achai» ∧ (p ∧ (h ∧ r → ¬e))

theorem criterion (p h r : Prop) (q : test «rav-achai» p h r True) :
    p ∧ (h → ¬r) ∧ test «rav-achai» p h r False := by
  simp [test] at * <;> grind

theorem boundary (p h : Prop) :
    test «rav-achai» p h True False ∧ ¬test «rav-achai» p h True True ↔ p ∧ h := by
  simp [test] at * <;> grind

end Talmud.KarkozRespectDistinction
