import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 69a:9-10. Rav Huna son of Rav Yehoshua’s reported inference contrasts three months with a third of seven.
MODEL: Reconstruct only the passage’s arithmetic. Express a third of the total duration as complete months plus zero, one or two thirds. No medical conclusion.
-/
namespace Talmud.ThirdPeriodChallenge
open Catalog

def test (v : Person) (duration months thirds : Nat) := v=«rav-huna-b-r-yehoshua» ∧ duration=3*months+thirds ∧ thirds<3

def attribution9 : List String := ["יתיב", "רבי", "יעקב", "מנהר", "פקוד", "קמיה", "דרבינא", "ויתיב", "וקאמר", "משמיה", "דרב", "הונא", "בריה", "דרב", "יהושע", "ש\"מ", "מדרבי", "כרוספדאי", "א\"ר", "שבתי", "יולדת", "לשבעה", "אין", "עוברה", "ניכר", "לשליש", "ימיה"]

def participant (p : Person) : Bool :=
  if p = «rav-yaakov-of-nehar-pekod» then decide ((attribution9.drop 1).take 4 = ["רבי", "יעקב", "מנהר", "פקוד"]) else
  if p = «ravina-unspecified» then decide ((attribution9.drop 6).take 1 = ["דרבינא"]) else
  if p = «rabbi-kruspedai» then decide ((attribution9.drop 16).take 2 = ["מדרבי", "כרוספדאי"]) else
  if p = «rabbi-shabbetai» then decide ((attribution9.drop 18).take 2 = ["א\"ר", "שבתי"]) else
  false

theorem gap (m t : Nat) (h : test «rav-huna-b-r-yehoshua» 7 m t) :
    (participant «rav-yaakov-of-nehar-pekod» = true ∧
     participant «ravina-unspecified» = true ∧
     participant «rabbi-kruspedai» = true ∧
     participant «rabbi-shabbetai» = true) ∧
    (m=2 ∧ t=1 ∧ 3*3-(3*m+t)=2) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem general (n m t k : Nat) (h : test «rav-huna-b-r-yehoshua» n m t) :
    (participant «rav-yaakov-of-nehar-pekod» = true ∧
     participant «ravina-unspecified» = true ∧
     participant «rabbi-kruspedai» = true ∧
     participant «rabbi-shabbetai» = true) ∧
    (m<k ↔ n<3*k) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem quotient (n m t : Nat) (h : test «rav-huna-b-r-yehoshua» n m t) :
    (participant «rav-yaakov-of-nehar-pekod» = true ∧
     participant «ravina-unspecified» = true ∧
     participant «rabbi-kruspedai» = true ∧
     participant «rabbi-shabbetai» = true) ∧
    (m=n/3 ∧ t=n%3) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.ThirdPeriodChallenge
