import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 6:1:9. Rabbi Shimon ben Eleazar adds a bridal-crown exemption to the three headband rules.
MODEL: Compare constraints on mixed fabric, susceptibility to lesions, permission to go out on Sabbath and bridal-crown status. Silence in the shorter report leaves a variable free.
-/
namespace Talmud.HeadbandFourthRule
open Catalog

def test (v : Person) (k m g b q : Prop) := v=«rabbi-shimon-b-elazar» ∧ (¬k ∧ ¬m ∧ ¬g ∧ (q → ¬b))

theorem criterion (k m g b : Prop) :
    test «rabbi-shimon-b-elazar» k m g b False ∧ ¬test «rabbi-shimon-b-elazar» k m g b True ↔ ¬k ∧ ¬m ∧ ¬g ∧ b := by
  simp [test] at * <;> grind

theorem boundary (k m g b : Prop) (q : test «rabbi-shimon-b-elazar» k m g b True) :
    test «rabbi-shimon-b-elazar» k m g (¬b) False ∧ ¬test «rabbi-shimon-b-elazar» k m g (¬b) True ∧ ¬g := by
  simp [test] at * <;> grind

end Talmud.HeadbandFourthRule
