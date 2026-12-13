import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 10b:25. Rabbi Yose bar Hanina reports the comparison of hospitality toward a scholar with daily offerings.
MODEL: Test the stated sufficient ground only. For two occasions model hosting and providing benefit as paired conditions on the same occasion, without a converse about all merit.
-/
namespace Talmud.HostBenefitConditions
open Catalog

def test (v : Person) (a b c d : Prop) := v=«rabbi-yose-b-chanina» ∧ (a ∧ b ∨ c ∧ d)

theorem criterion (a b c d : Prop) :
    (a ∨ c) ∧ (b ∨ d) ∧ ¬test «rabbi-yose-b-chanina» a b c d ↔ a ∧ ¬b ∧ ¬c ∧ d ∨ ¬a ∧ b ∧ c ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (a b c : Prop) :
    test «rabbi-yose-b-chanina» a b c True ∧ ¬test «rabbi-yose-b-chanina» a b c False ↔ c ∧ ¬(a ∧ b) := by
  simp [test] at * <;> grind

end Talmud.HostBenefitConditions
