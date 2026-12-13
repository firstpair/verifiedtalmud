import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 38b:8. Rav Hisda places the competing fine recipients in the case of a young woman formerly betrothed and divorced.
MODEL: Track a reading awarding the fine to her instead of her father in this sequence. Outside it retain only the default for this comparison. Neither transmission is chosen.
-/
namespace Talmud.FineRecipientException
open Catalog

def test (v : Person) (b d h : Prop) := v=«rav-chisda» ∧ (b ∧ d ∧ h)

theorem criterion (b d : Prop) :
    (test «rav-chisda» b d True ↔ test «rav-chisda» b d False) ↔ ¬b ∨ ¬d := by
  simp [test] at * <;> grind

theorem boundary (b d h : Prop) (q : ¬test «rav-chisda» b d h) (k : test «rav-chisda» True d h) :
    ¬b ∧ d ∧ h := by
  simp [test] at * <;> grind

end Talmud.FineRecipientException
