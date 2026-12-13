import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 61b:13. Rava distinguishes the origin of the fire and customary storage in explaining Rabbi Yehuda’s broader compensation.
MODEL: Compare the Sages and Rabbi Yehuda within Rava’s account. The second person identifies the broader party only. Let o denote origin on the other party’s property.
-/
namespace Talmud.ConcealedPropertyAxes
open Catalog

def test (v w : Person) (b o c : Prop) := v=«rava» ∧ w=«rabbi-yehudah-b-ilai» ∧ (b ∨ o ∧ c)

theorem criterion (o c : Prop) :
    test «rava» «rabbi-yehudah-b-ilai» True o c ∧ ¬test «rava» «rabbi-yehudah-b-ilai» False o c ↔ ¬o ∨ ¬c := by
  simp [test,«rava»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (c : Prop) :
    test «rava» «rabbi-yehudah-b-ilai» False True c ∧ ¬test «rava» «rabbi-yehudah-b-ilai» False False c ↔ c := by
  simp [test,«rava»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.ConcealedPropertyAxes
