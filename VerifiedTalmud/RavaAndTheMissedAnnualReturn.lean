import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 62b:3–4. Compare Rav Reḥumi’s custom of returning each year with the reported study periods. For an absence spanning whole years and ending at the next visit, the two-year bound is compatible with missing a customary visit exactly at two years. In this whole-year comparison extending the limit from two years to three adds exactly the case of two missed anniversaries. The narrative does not say Rav Reḥumi actually stayed away that long. -/
namespace Talmud.RavaAndTheMissedAnnualReturn
open Catalog

def paragraph3 : List String := ["הספנים", "אחת", "לששה", "חדשים", "דברי", "ר'", "אליעזר:", "אמר", "רב", "ברונא", "אמר", "רב", "הלכה", "כר\"א", "אמר", "רב", "אדא", "בר", "אהבה", "אמר", "רב", "זו", "דברי", "ר'", "אליעזר", "אבל", "חכמים", "אומרים", "התלמידים", "יוצאין", "לת\"ת", "ב'", "וג'", "שנים", "שלא", "ברשות", "אמר", "רבא", "סמכו", "רבנן", "אדרב", "אדא", "בר", "אהבה", "ועבדי", "עובדא", "בנפשייהו"]
def paragraph4 : List String := ["כי", "הא", "דרב", "רחומי", "הוה", "שכיח", "קמיה", "דרבא", "במחוזא", "הוה", "רגיל", "דהוה", "אתי", "לביתיה", "כל", "מעלי", "יומא", "דכיפורי", "יומא", "חד", "משכתיה", "שמעתא", "הוה", "מסכיא", "דביתהו", "השתא", "אתי", "השתא", "אתי", "לא", "אתא", "חלש", "דעתה", "אחית", "דמעתא", "מעינה", "הוה", "יתיב", "באיגרא", "אפחית", "איגרא", "מתותיה", "ונח", "נפשיה"]

def words : List String := paragraph3 ++ paragraph4
def annual (missed : Nat) := missed = 0
def within (years limit : Nat) := years ≤ limit

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 10).take 3 = ["אמר", "רב", "הלכה"]) else
  if p = «rava» then decide ((words.drop 37).take 1 = ["רבא"]) else
  if p = «rav-berona» then decide ((words.drop 8).take 2 = ["רב", "ברונא"]) else
  if p = «rav-rechumi» then decide ((words.drop 49).take 2 = ["דרב", "רחומי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((paragraph3.drop 5).take 2 = ["ר'", "אליעזר:"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((paragraph3.drop 15).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase (y : Nat) :
    (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-berona» = true ∧
     inPassage «rav-rechumi» = true ∧
     (words.drop 28).take 8 = ["התלמידים", "יוצאין", "לת\"ת", "ב'", "וג'", "שנים", "שלא", "ברשות"] ∧
     (words.drop 56).take 9 = ["הוה", "רגיל", "דהוה", "אתי", "לביתיה", "כל", "מעלי", "יומא", "דכיפורי"]) ∧
    (0 < y → ((within y 2 ∧ ¬ annual (y-1)) ↔ y = 2))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold annual within
  omega

theorem consequence (y : Nat) :
    (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-berona» = true ∧
     inPassage «rav-rechumi» = true ∧
     (words.drop 36).take 4 = ["אמר", "רבא", "סמכו", "רבנן"] ∧
     (words.drop 65).take 4 = ["יומא", "חד", "משכתיה", "שמעתא"] ∧
     (words.drop 72).take 6 = ["השתא", "אתי", "השתא", "אתי", "לא", "אתא"]) ∧
    ((within y 3 ∧ ¬ within y 2) ↔ y - 1 = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold within
  omega

end Talmud.RavaAndTheMissedAnnualReturn
