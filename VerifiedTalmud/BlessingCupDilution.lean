import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 97b:6. Rabbi Yose bar Hanina reports agreement that water is needed for the cup of blessing.
MODEL: Model a necessary condition only. Test the proposed complete exclusion of diluted wine on the assumption that the blessing cup standard is relevant to the comparison. Do not infer sufficiency of dilution.
-/
namespace Talmud.BlessingCupDilution
open Catalog

def test (v : Person) (b d x : Prop) := v=«rabbi-yose-b-chanina» ∧ ((b → d) ∧ (x → ¬d))

theorem criterion (b x : Prop) :
    (∃ d : Prop, test «rabbi-yose-b-chanina» b d x) ↔ ¬(b ∧ x) := by
  constructor
  · rintro ⟨d, hd⟩
    simp [test] at hd
    grind
  · intro h
    exact ⟨b, by simp [test] <;> grind⟩

theorem boundary (b d x : Prop) (q : test «rabbi-yose-b-chanina» b d x) :
    (¬test «rabbi-yose-b-chanina» b False x ↔ b ∧ d) ∧ (¬test «rabbi-yose-b-chanina» b True x ↔ x ∧ ¬d) := by
  simp [test] at * <;> grind

end Talmud.BlessingCupDilution
