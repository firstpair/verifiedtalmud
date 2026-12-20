import VerifiedTalmud.Catalog
/-! 64a:9. After Ravina’s objection to Rav Ukva bar Ḥama, Rava addresses the prohibition. Record both prohibition and a Torah basis for the consequence at issue. A rabbinic ground can leave the first coordinate unchanged while changing the second. The answer classifies the verse for unopened eyes as support for a rabbinic rule. In this two-source representation, prohibition without the stronger consequence has precisely one explanation. -/
namespace Talmud.TheEggAndTheSupportingVerse
open Catalog

def words : List String := ["אי", "הכי", "מאי", "איריא", "דטמאה", "אפילו", "דטהורה", "נמי", "דתניא", "(ויקרא", "יא,", "מא)", "כל", "השרץ", "השורץ", "על", "הארץ"]
def context64ap7 : List String := ["אמר", "מר", "חלבון", "וחלמון", "מעורבין", "זה", "בזה", "בידוע", "שהיא", "ביצת", "השרץ", "למאי", "הלכתא", "אמר", "רב", "עוקבא", "בר", "חמא", "לומר", "שאם", "ריקמה", "וניקבה", "(בכעדשה", "מטמא)"]
def context64ap8 : List String := ["מתקיף", "לה", "רבינא", "ודלמא", "דנחש", "היא", "אלא", "אמר", "רבא", "שאם", "ריקמה", "ואכלה", "לוקה", "עליה", "משום", "שרץ", "השורץ", "על", "הארץ"]
def context64bp1 : List String := ["לרבות", "אפרוחים", "שלא", "נפתחו", "עיניהם", "מדרבנן", "וקרא", "אסמכתא", "בעלמא"]


def forceOfRule (torah rabbinic : Bool) := (torah || rabbinic, torah)

def inPassage (p : Person) : Bool :=
  if p = «mar-ukva-b-chama» then decide ((context64ap7.drop 14).take 4 = ["רב", "עוקבא", "בר", "חמא"]) else
  if p = «ravina-(i)» then decide ((context64ap8.drop 2).take 1 = ["רבינא"]) else
  if p = «rava» then decide ((context64ap8.drop 8).take 1 = ["רבא"]) else
  false

theorem differentSource (r : Bool) :
    (inPassage «mar-ukva-b-chama» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (context64bp1.drop 0).take 9 = ["לרבות", "אפרוחים", "שלא", "נפתחו", "עיניהם", "מדרבנן", "וקרא", "אסמכתא", "בעלמא"] ∧
     (words.drop 0).take 8 = ["אי", "הכי", "מאי", "איריא", "דטמאה", "אפילו", "דטהורה", "נמי"]) ∧
    ((forceOfRule true r).1 = (forceOfRule false true).1 ∧ (forceOfRule true r).2 ≠ (forceOfRule false true).2) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem support (t r : Bool) :
    (inPassage «rava» = true ∧
     (context64bp1.drop 0).take 9 = ["לרבות", "אפרוחים", "שלא", "נפתחו", "עיניהם", "מדרבנן", "וקרא", "אסמכתא", "בעלמא"] ∧
     (words.drop 12).take 5 = ["כל", "השרץ", "השורץ", "על", "הארץ"]) ∧
    (((forceOfRule t r).1 = true ∧ (forceOfRule t r).2 = false) ↔ t = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

end Talmud.TheEggAndTheSupportingVerse
