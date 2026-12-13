import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 142a:9-11. Rava supports Rav Hisda’s distinction of purpose by the cushion ruling.
MODEL: Compare needing the place with needing the object. Restrict the model to the interpretive claim that one purpose explains both clauses. Let a and b mark unrestricted movement in their respective examples.
-/
namespace Talmud.CushionPurposeTransfer
open Catalog

def test (v w : Person) (p a b : Prop) := v=«rav-chisda» ∧ w=«rava» ∧ ((a ↔ p) ∧ (b ↔ p))

theorem criterion (a b : Prop) :
    (∃ p : Prop, test «rav-chisda» «rava» p a b) ↔ (a ↔ b) := by
  constructor
  · rintro ⟨p,h⟩
    simp [test] at h
    grind
  · intro h
    exact ⟨a, by simp [test] <;> grind⟩

theorem boundary (p a b : Prop) (q : test «rav-chisda» «rava» p a b) :
    test «rav-chisda» «rava» (¬p) (¬a) (¬b) ∧ ¬test «rav-chisda» «rava» (¬p) a (¬b) := by
  simp [test,«rav-chisda»,«rava»] at * <;> grind

end Talmud.CushionPurposeTransfer
