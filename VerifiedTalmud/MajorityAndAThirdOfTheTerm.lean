import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 69a:11. Rabbi Yaakov of Nehar Pekod raises the inference before Ravina at 69a:9–10. In the proposed model one third of a term of n months equals n thirds of a month. Ravina’s reply uses the nine-month majority for the legal calculation. This is a reconstruction of the argument in the text. -/
namespace Talmud.MajorityAndAThirdOfTheTerm
open Catalog

def words : List String := ["א\"ל", "לעולם", "אימא", "לך", "עוברה", "ניכר", "לשליש", "ימיה", "זיל", "בתר", "רובא"]

def context69ap9 : List String := ["יתיב", "רבי", "יעקב", "מנהר", "פקוד", "קמיה", "דרבינא", "ויתיב", "וקאמר", "משמיה", "דרב", "הונא", "בריה", "דרב", "יהושע", "ש\"מ", "מדרבי", "כרוספדאי", "א\"ר", "שבתי", "יולדת", "לשבעה", "אין", "עוברה", "ניכר", "לשליש", "ימיה"]
abbrev visible2018 (term elapsedThirds : Nat) := term ≤ elapsedThirds
def inPassage (p : Person) : Bool :=
  if p = «rav-yaakov-of-nehar-pekod» then decide ((context69ap9.drop 1).take 4 = ["רבי", "יעקב", "מנהר", "פקוד"]) else
  if p = «ravina-unspecified» then decide ((context69ap9.drop 6).take 1 = ["דרבינא"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «rav-yaakov-of-nehar-pekod» = true ∧
     inPassage «ravina-unspecified» = true ∧
     (words.drop 1).take 7 = ["לעולם", "אימא", "לך", "עוברה", "ניכר", "לשליש", "ימיה"]) ∧
    ((visible2018 7 t ∧ ¬ visible2018 9 t) ↔ t = 7 ∨ t = 8) := by
  refine ⟨by decide, ?_⟩
  unfold visible2018
  omega

theorem consequence (m : Nat) :
    (inPassage «rav-yaakov-of-nehar-pekod» = true ∧
     inPassage «ravina-unspecified» = true ∧
     (words.drop 4).take 7 = ["עוברה", "ניכר", "לשליש", "ימיה", "זיל", "בתר", "רובא"]) ∧
    ((visible2018 9 (3*m) ∧ ¬ visible2018 9 (3*(m-1))) ↔ m = 3) := by
  refine ⟨by decide, ?_⟩
  unfold visible2018
  omega

end Talmud.MajorityAndAThirdOfTheTerm
