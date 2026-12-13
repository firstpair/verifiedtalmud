import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 13b:9. The alternate report of Rava pairs impurity by carrying with absence of tent impurity for the cited offering.
MODEL: Use separate flags for the two modes. Leave the identity of the opposing Rabbi Yehuda ben Beteira unspecified.
-/
namespace Talmud.CarryingOnly
open Catalog

def test (v : Person) (carry tent : Prop) := v=«rava» ∧ carry ∧ ¬tent

theorem counter (c t : Prop) :
    test «rava» c t ↔ ¬(c → t) := by
  simp [test] at * <;> grind

theorem asymmetric (c t : Prop) (h : test «rava» c t) :
    ¬test «rava» t c ∧ (t → c) := by
  simp [test] at * <;> grind

end Talmud.CarryingOnly
