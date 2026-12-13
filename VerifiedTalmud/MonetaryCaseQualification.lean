import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 26b:6-7. Rav qualifies the Mishnah’s monetary case by prevailing authority.
MODEL: Restrict to the passage’s two categories and its historical premise.
-/
namespace Talmud.MonetaryCaseQualification
open Catalog

def test (v : Person) (m a : Prop) := v=«rav» ∧ (m ∧ a)

theorem criterion (m a : Prop) :
    m ∧ ¬test «rav» m a ↔ m ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (m a : Prop) :
    ¬test «rav» m True ∧ ¬test «rav» True a ↔ ¬m ∧ ¬a := by
  simp [test] at * <;> grind

end Talmud.MonetaryCaseQualification
