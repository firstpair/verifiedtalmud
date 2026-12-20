import VerifiedTalmud.Catalog
import VerifiedTalmud.OwnerAndOfferingInFourServices
import VerifiedTalmud.AfterAChangeOfDesignation
/-! 4b:16–17, 4b:18, 4b:23–25, 4b:26–27, 4b:28. Code the first standard by liability outside and the second by the northern requirement in the stated comparison. Each adds one different act to slaughter. Take the union of the two criteria in the first reading. This step alone leaves conveyance outside the union. Keep the two intention requirements distinct. Apply them together to the linked offerings despite the additional rites of peace offerings. Hold other validity conditions fixed. Use the gift reading from the opening discussion to separate the credit test from unconditional invalidation on a deviation. One supplies the intention requirement and the other the possibility of validity without credit. Keeping exactly one leaves exactly one of these two conclusions unsupported in this argument. -/
namespace Talmud.TwoStandardsOfSimilarity
open Catalog

def paragraph16 : List String := ["אי", "מה", "הפרט", "מפורש", "עבודה", "וחייבין", "עליה", "בחוץ", "אף", "כל", "עבודה", "וחייבין", "עליה", "בחוץ", "שחיטה", "וזריקה", "אין", "קבלה", "והולכה", "לא"]
def paragraph17 : List String := ["אי", "נמי", "מה", "הפרט", "מפורש", "דבר", "הטעון", "צפון", "וישנו", "בחטאות", "הפנימיות", "אף", "כל", "הטעון", "צפון", "וישנו", "בחטאות", "הפנימיות", "שחיטה", "וקבלה", "אין", "זריקה", "לא"]
def paragraph18 : List String := ["איכא", "למימר", "הכי", "ואיכא", "למימר", "הכי", "שקולין", "הן", "ויבאו", "שניהן", "לישנא", "אחרינא", "וחדא", "חדא", "תיקו", "במילתא"]
def paragraph23 : List String := ["אשכחן", "שלמים", "שאר", "כל", "קדשים", "מנלן"]
def paragraph24 : List String := ["וכי", "תימא", "נילף", "משלמים", "מה", "לשלמים", "שכן", "טעונין", "סמיכה", "ונסכים", "ותנופת", "חזה", "ושוק"]
def paragraph25 : List String := ["אלא", "אמר", "קרא", "(ויקרא", "ז,", "לז)", "זאת", "התורה", "לעולה", "ולמנחה", "ולחטאת", "ולאשם", "ולמילואים", "ולזבח", "השלמים", "היקישן", "הכתוב", "לשלמים", "מה", "שלמים", "בין", "שינוי", "קודש", "בין", "שינוי", "בעלים", "בעינן", "לשמה", "אף", "כל", "בין", "שינוי", "קודש", "בין", "שינוי", "בעלים", "בעינן", "לשמה"]
def paragraph26 : List String := ["אימא", "היכא", "דשחיט", "להו", "שלא", "לשמה", "ליפסלו"]
def paragraph27 : List String := ["אמר", "קרא", "(דברים", "כג,", "כד)", "מוצא", "שפתיך", "תשמור", "ועשית", "כאשר", "נדרת", "וגו'", "האי", "נדבה", "נדר", "הוא", "[אלא]", "אם", "כמה", "שנדרת", "עשית", "יהא", "נדר", "ואם", "לאו", "יהא", "נדבה"]
def paragraph28 : List String := ["ואיצטריך", "מוצא", "שפתיך", "ואיצטריך", "זאת", "התורה", "דאי", "כתב", "רחמנא", "מוצא", "(הוה", "אמינא)"]
def context4bp13 : List String := ["רבינא", "אמר", "לעולם", "דנין", "ולה", "חזר", "וכלל"]
def context4bp15 : List String := ["כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "עבודה", "ובעינן", "לשמן", "אף", "כל", "עבודה", "ובעינן", "לשמן"]
def context4bp22 : List String := ["א\"כ", "נכתוב", "שלמי", "מאי", "שלמים", "לרבות", "כל", "שלמים"]
def context5ap1 : List String := ["לא", "ידע", "במאי", "כתב", "רחמנא", "זאת", "התורה", "ואי", "כתב", "רחמנא", "זאת", "התורה", "הוה", "אמינא", "ליפסלו", "כתב", "רחמנא", "מוצא", "שפתיך"]
def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph23 ++ paragraph24 ++ paragraph25 ++ paragraph26 ++ paragraph27 ++ paragraph28

open OwnerAndOfferingInFourServices
def outside (a : Act) := decide (a = .slaughter ∨ a = .apply)
def north (a : Act) := decide (a = .slaughter ∨ a = .receive)
def credited (kind owner : Bool) := kind && owner

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context4bp13.drop 0).take 2 = ["רבינא", "אמר"]) else
  false

theorem disjointAdditions (a : Act) :
    (inPassage «ravina-(i)» = true ∧
     (context4bp15.drop 7).take 2 = ["כעין", "הפרט"] ∧
     (words.drop 14).take 6 = ["שחיטה", "וזריקה", "אין", "קבלה", "והולכה", "לא"] ∧
     (words.drop 38).take 5 = ["שחיטה", "וקבלה", "אין", "זריקה", "לא"]) ∧
    (outside a ≠ north a ↔ a = .receive ∨ a = .apply) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem combineProposals (a : Act) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 49).take 4 = ["שקולין", "הן", "ויבאו", "שניהן"]) ∧
    ((outside a || north a) = false ↔ a = .convey) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem linkedOfferings (k o : Bool) :
    ((context4bp22.drop 5).take 3 = ["לרבות", "כל", "שלמים"] ∧
     (words.drop 61).take 4 = ["שאר", "כל", "קדשים", "מנלן"] ∧
     (words.drop 71).take 4 = ["שכן", "טעונין", "סמיכה", "ונסכים"] ∧
     (words.drop 93).take 3 = ["היקישן", "הכתוב", "לשלמים"]) ∧
    (credited k o ≠ k ↔ k = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases o <;> decide

theorem validAndUncredited (f l : Bool) :
    ((words.drop 116).take 7 = ["אימא", "היכא", "דשחיט", "להו", "שלא", "לשמה", "ליפסלו"] ∧
     (words.drop 140).take 10 = ["אם", "כמה", "שנדרת", "עשית", "יהא", "נדר", "ואם", "לאו", "יהא", "נדבה"]) ∧
    ((AfterAChangeOfDesignation.credit f l ≠ true) ↔ f = false ∨ l = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

theorem bothVerses (r v : Bool) :
    ((context5ap1.drop 0).take 3 = ["לא", "ידע", "במאי"] ∧
     (context5ap1.drop 12).take 3 = ["הוה", "אמינא", "ליפסלו"] ∧
     (words.drop 150).take 6 = ["ואיצטריך", "מוצא", "שפתיך", "ואיצטריך", "זאת", "התורה"]) ∧
    ((r || v) = true ∧ (r && v) = false ↔ r ≠ v) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases v <;> decide

end Talmud.TwoStandardsOfSimilarity
