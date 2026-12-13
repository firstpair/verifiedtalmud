import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 23a:1. Rabbi Eliezer and Rabbi Yehoshua dispute a vow after consecration and Rabban Shimon ben Gamliel addresses guarantor collusion.
MODEL: Fix the lien and divorce setting. Track affirmative requirements stated for each setting only. A missing ground is not a negative decision in a different case.
-/
namespace Talmud.MarriageLienPrecautions
open Catalog

def test (v : Person) (d c g : Prop) := d ∧ (v=«rabbi-eliezer-b-hyrcanus» ∧ c ∨ v=«rabban-shimon-b-gamliel-(ii)» ∧ g)

theorem criterion (d c g : Prop) :
    test «rabbi-eliezer-b-hyrcanus» d c g ∧ ¬test «rabbi-yehoshua-b-hananyah» d c g ↔ d ∧ c := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (d c g : Prop) (h : test «rabban-shimon-b-gamliel-(ii)» d c g) :
    test «rabbi-eliezer-b-hyrcanus» d c g ↔ c ∧ g := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.MarriageLienPrecautions
