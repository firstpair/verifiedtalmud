import VerifiedTalmud.Catalog
/-! 4b:3–4, 4b:10–11, 4b:13. Test the proposed implication across the three relationships in the discussion. The yevama defeats a universal implication from intercourse to money. The maidservant also has a distinctive monetary exit. The maidservant, acquired for a different purpose, witnesses the failure in the other direction. The two scriptural conclusions for ordinary betrothal are held fixed in the table. The proposed source and target share the mode but differ on an existing levirate bond. Restricting the inference to already bound cases therefore leaves ordinary betrothal undecided without the verse. -/
namespace Talmud.FailedAnalogiesForTheTwoModes
open Catalog

def paragraph3 : List String := ["ותנא", "מייתי", "לה", "מהכא", "דתניא", "(דברים", "כד,", "א)", "כי", "יקח", "איש", "אשה", "ובעלה", "והיה", "אם", "לא", "תמצא", "חן", "בעיניו", "כי", "מצא", "בה", "וגו'", "אין", "קיחה", "אלא", "בכסף", "וכן", "הוא", "אומר", "(בראשית", "כג,", "יג)", "נתתי", "כסף", "השדה", "קח", "ממני"]
def paragraph4 : List String := ["והלא", "דין", "הוא", "ומה", "אמה", "העבריה", "שאינה", "נקנית", "בביאה", "נקנית", "בכסף", "זו", "שנקנית", "בביאה", "אינו", "דין", "שתקנה", "בכסף"]
def paragraph10 : List String := ["ובעלה", "מלמד", "שנקנית", "בביאה", "והלא", "דין", "הוא", "ומה", "יבמה", "שאין", "נקנית", "בכסף", "נקנית", "בביאה", "זו", "שנקנית", "בכסף", "אינו", "דין", "שנקנית", "בביאה"]
def paragraph11 : List String := ["אמה", "העבריה", "תוכיח", "שנקנית", "בכסף", "ואין", "נקנית", "בביאה", "מה", "לאמה", "העבריה", "שאין", "קנינה", "לשום", "אישות", "תאמר", "בזו", "שקנינה", "לשום", "אישות"]
def paragraph13 : List String := ["מה", "ליבמה", "שכן", "זקוקה", "ועומדת", "תאמר", "בזו", "שאין", "זקוקה", "ועומדת", "תלמוד", "לומר", "ובעלה:"]
def context4bp12 : List String := ["ת\"ל", "ובעלה", "ולמה", "לי", "קרא", "הא", "אתיא", "לה", "אמר", "רב", "אשי", "משום", "דאיכא", "למימר", "מעיקרא", "דדינא", "פירכא", "מהיכא", "קא", "מייתית", "לה", "מיבמה"]
def context4bp5 : List String := ["יבמה", "תוכיח", "שנקנית", "בביאה", "ואינה", "נקנית", "בכסף", "מה", "ליבמה", "שכן", "אין", "נקנית", "בשטר", "תאמר", "בזו", "שנקנית", "בשטר"]
def context4bp7 : List String := ["מהיכא", "קא", "מייתית", "לה", "מאמה", "העבריה", "מה", "לאמה", "העבריה", "שכן", "יוצאה", "בכסף", "תאמר", "בזו", "שאינה", "יוצאה", "בכסף", "ת\"ל", "כי", "יקח", "איש"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph10 ++ paragraph11 ++ paragraph13

inductive Relationship where
  | maid | levir | ordinary
  deriving DecidableEq
open Relationship
def money : Relationship → Bool
  | levir => false
  | _ => true
def unionMode : Relationship → Bool
  | maid => false
  | _ => true
def alreadyBound (r : Relationship) := r == levir

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context4bp12.drop 8).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem firstDirection (r : Relationship) :
    ((context4bp5.drop 0).take 7 = ["יבמה", "תוכיח", "שנקנית", "בביאה", "ואינה", "נקנית", "בכסף"] ∧
     (context4bp7.drop 6).take 6 = ["מה", "לאמה", "העבריה", "שכן", "יוצאה", "בכסף"] ∧
     (words.drop 23).take 4 = ["אין", "קיחה", "אלא", "בכסף"] ∧
     (words.drop 49).take 7 = ["זו", "שנקנית", "בביאה", "אינו", "דין", "שתקנה", "בכסף"]) ∧
    ((unionMode r = true ∧ money r = false) ↔ r = levir) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem reverse (r : Relationship) :
    ((words.drop 70).take 7 = ["זו", "שנקנית", "בכסף", "אינו", "דין", "שנקנית", "בביאה"] ∧
     (words.drop 77).take 8 = ["אמה", "העבריה", "תוכיח", "שנקנית", "בכסף", "ואין", "נקנית", "בביאה"]) ∧
    ((money r = true ∧ unionMode r = false) ↔ r = maid) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem priorBond (r : Relationship) :
    (inPassage «rav-ashi» = true ∧
     (context4bp12.drop 17).take 5 = ["מהיכא", "קא", "מייתית", "לה", "מיבמה"] ∧
     (words.drop 97).take 5 = ["מה", "ליבמה", "שכן", "זקוקה", "ועומדת"] ∧
     (words.drop 107).take 3 = ["תלמוד", "לומר", "ובעלה:"]) ∧
    ((unionMode r = true ∧ alreadyBound r = false) ↔ r = ordinary) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FailedAnalogiesForTheTwoModes
