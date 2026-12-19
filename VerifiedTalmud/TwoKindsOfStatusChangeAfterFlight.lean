import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 71b:8–15. The challenge to Rabbi Ḥanina compares an age-dependent classification. Assume the person has passed out of that class. The answer treats a final judgment differently from a pending one. For the conversion comparison assume the procedure changed. Encode increasing severity by larger ranks. The last reply includes a lesser outcome in a greater one. The ensuing exchange supplies a different premise for Rabbi Shimon through the school of Menashe, allowing equal ranks. -/
namespace Talmud.TwoKindsOfStatusChangeAfterFlight
open Catalog

def paragraph8 : List String := ["לא", "שאני", "הכא", "דאי", "עבד", "השתא", "לאו", "בר", "קטלא", "הוא"]
def paragraph9 : List String := ["ת\"ש", "אם", "משנגמר", "דינו", "ברח", "ואחר", "כך", "הקיף", "זקן", "התחתון", "חייב", "נגמר", "דינו", "קאמרת", "נגמר", "דינו", "גברא", "קטילא", "הוא"]
def paragraph10 : List String := ["תא", "שמע", "בן", "נח", "שהכה", "את", "חבירו", "ובא", "על", "אשת", "חבירו", "ונתגייר", "פטור", "עשה", "כן", "בישראל", "ונתגייר", "חייב", "ואמאי", "נימא", "הואיל", "ואישתני", "אישתני"]
def paragraph11 : List String := ["דינו", "ומיתתו", "בעינן", "והאי", "דינו", "אישתני", "מיתתו", "לא", "אישתני"]
def paragraph12 : List String := ["בשלמא", "רוצח", "מעיקרא", "סייף", "והשתא", "סייף", "אלא", "אשת", "איש", "מעיקרא", "סייף", "והשתא", "חנק"]
def paragraph13 : List String := ["בנערה", "המאורסה", "דאידי", "ואידי", "בסקילה"]
def paragraph14 : List String := ["והא", "עשה", "כן", "בישראל", "דומיא", "דאשת", "חבירו", "קתני"]
def paragraph15 : List String := ["אלא", "קלה", "בחמורה", "מישך", "שייכא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
def context71bp6 : List String := ["גמ׳", "אמר", "ר'", "חנינא", "בן", "נח", "שבירך", "את", "השם", "ואחר", "כך", "נתגייר", "פטור", "הואיל", "ונשתנה", "דינו", "(נשתנה)", "מיתתו"]
def context71bp17 : List String := ["רבי", "שמעון", "סבר", "לה", "כתנא", "דבי", "מנשה", "דאמר", "כל", "מיתה", "האמורה", "לבני", "נח", "אינה", "אלא", "חנק"]
def context71bp7 : List String := ["נימא", "מסייעא", "ליה", "ברח", "עד", "שלא", "נגמר", "דינו", "ואח\"כ", "הקיף", "זקן", "התחתון", "פטור", "מאי", "טעמא", "לאו", "משום", "דאמרינן", "הואיל", "ואישתני", "אישתני"]
def context71bp16 : List String := ["הניחא", "לרבנן", "דאמרי", "סייף", "חמור", "אלא", "לרבי", "שמעון", "דאמר", "חנק", "חמור", "מאי", "איכא", "למימר"]
def exemptAfterAge (finalized qualifiesNow : Bool) := !finalized && !qualifiesNow
def change (before after : Nat) := before < after
def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((context71bp6.drop 1).take 3 = ["אמר", "ר'", "חנינא"]) else
  if p = «shimon-bar-yochai» then decide ((context71bp17.drop 0).take 2 = ["רבי", "שמעון"]) else
  if p = «school-of-menashe-sanhedrin» then decide ((context71bp17.drop 4).take 3 = ["כתנא", "דבי", "מנשה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 3).take 7 = ["דאי", "עבד", "השתא", "לאו", "בר", "קטלא", "הוא"] ∧
     (words.drop 11).take 4 = ["אם", "משנגמר", "דינו", "ברח"] ∧
     (words.drop 21).take 3 = ["נגמר", "דינו", "קאמרת"]) ∧
    (((context71bp7.drop 3).take 5 = ["ברח", "עד", "שלא", "נגמר", "דינו"]) ∧ (exemptAfterAge f false = true ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «school-of-menashe-sanhedrin» = true ∧
     (words.drop 40).take 2 = ["ונתגייר", "פטור"] ∧
     (words.drop 52).take 3 = ["דינו", "ומיתתו", "בעינן"] ∧
     (words.drop 63).take 4 = ["מעיקרא", "סייף", "והשתא", "סייף"] ∧
     (words.drop 76).take 3 = ["דאידי", "ואידי", "בסקילה"] ∧
     (words.drop 83).take 4 = ["דומיא", "דאשת", "חבירו", "קתני"] ∧
     (words.drop 88).take 4 = ["קלה", "בחמורה", "מישך", "שייכא"]) ∧
    (((context71bp16.drop 0).take 5 = ["הניחא", "לרבנן", "דאמרי", "סייף", "חמור"] ∧ (context71bp17.drop 8).take 8 = ["כל", "מיתה", "האמורה", "לבני", "נח", "אינה", "אלא", "חנק"]) ∧ ((¬ change a b ↔ a = b ∨ b < a) ∧ (b ≤ a → b ≠ a → change b a))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold change
  omega

end Talmud.TwoKindsOfStatusChangeAfterFlight
