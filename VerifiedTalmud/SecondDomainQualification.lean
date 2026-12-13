import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 11:1:5. Rabbi Isaac ben Eleazar tests Rabbi Akiva’s attribution of rest while Rabbi Huna requires a second private domain.
MODEL: Fix recollection while over the public domain. Compare the proposed sufficiency of deemed rest with the added necessary destination condition on the proposed double count. This is not an assertion of sufficiency for all transfers.
-/
namespace Talmud.SecondDomainQualification
open Catalog

def test (v : Person) (r s : Prop) := v=«rabbi-yitzhak-b-elazar» ∧ r ∨ v=«rabbi-akiva» ∧ r ∧ s

theorem criterion (r s : Prop) :
    test «rabbi-yitzhak-b-elazar» r s ∧ ¬test «rabbi-akiva» r s ↔ r ∧ ¬s := by
  simp [test,«rabbi-yitzhak-b-elazar»,«rabbi-akiva»] at * <;> grind

theorem boundary (r s : Prop) (q : ¬test «rabbi-akiva» r s) :
    test «rabbi-akiva» r True ↔ test «rabbi-yitzhak-b-elazar» r s ∧ ¬s := by
  simp [test,«rabbi-yitzhak-b-elazar»,«rabbi-akiva»] at * <;> grind

end Talmud.SecondDomainQualification
