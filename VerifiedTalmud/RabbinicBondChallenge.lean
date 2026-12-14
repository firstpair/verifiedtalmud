import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 58b:6-7. The challenge to Rabbi Yohanan asks whether Rabbi Meir’s exclusion extends to a rabbinic impediment.
MODEL: Represent the Torah case as included and the rabbinic case as needing an extra extension. Do not settle the later response. Track only a proposed basis for exclusion.
-/
namespace Talmud.RabbinicBondChallenge
open Catalog

def test (v w : Person) (t r e : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-meir» ∧ (t ∨ r ∧ e)

theorem criterion (t r : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-meir» t r True ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-meir» t r False ↔ ¬t ∧ r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-meir»] at * <;> grind

theorem boundary (t r e : Prop) (h : test «rabbi-yochanan-b-napacha» «rabbi-meir» t r e) (q : ¬t) :
    r ∧ e ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-meir» t False e := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-meir»] at * <;> grind

end Talmud.RabbinicBondChallenge
