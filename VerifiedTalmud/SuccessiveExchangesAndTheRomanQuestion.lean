import VerifiedTalmud.Catalog
/-! 54b:8–14. Index produce, meat, fish, wine and oil in order. Keep the original and replace each payment with the next. This computation concerns seventh-year produce alone and leaves the dispute about generalizing paired texts open. The Roman exchange distinguishes necessary objects such as the sun from others. Model the suggested inference by worshippers as a contrast in survival. Ordinary persistence of both classes removes that contrast, leaving the question of responsibility separate. -/
namespace Talmud.SuccessiveExchangesAndTheRomanQuestion
open Catalog

def paragraph8 : List String := ["עבודת", "כוכבים", "הא", "דאמרן", "שביעית", "דכתיב", "(ויקרא", "כה,", "יב)", "כי", "יובל", "היא", "קדש", "תהיה", "לכם", "מה", "קדש", "תופס", "את", "דמיו", "ואסור", "אף", "שביעית", "תופסת", "את", "דמיה", "ואסורה"]
def paragraph9 : List String := ["אי", "מה", "קדש", "תופס", "את", "דמיו", "ויוצא", "לחולין", "אף", "שביעית", "תופסת", "את", "דמיה", "ויוצאה", "לחולין", "ת\"ל", "תהיה", "בהוייתה", "תהא"]
def paragraph10 : List String := ["הא", "כיצד", "לקח", "בפירות", "שביעית", "בשר", "אלו", "ואלו", "מתבערין", "בשביעית", "לקח", "בבשר", "דגים", "יצא", "בשר", "נכנסו", "דגים", "בדגים", "יין", "יצאו", "דגים", "נכנס", "יין", "ביין", "שמן", "יצא", "יין", "ונכנס", "שמן", "הא", "כיצד", "אחרון", "אחרון", "נתפס", "בשביעית", "ופרי", "עצמו", "אסור"]
def paragraph11 : List String := ["ואידך", "קסבר", "שני", "כתובין", "הבאין", "כאחד", "מלמדין", "ואיצטריך", "הוא", "למעוטינהו:"]
def paragraph12 : List String := ["מתני׳", "שאלו", "את", "הזקנים", "ברומי", "אם", "אין", "רצונו", "בעבודת", "כוכבים", "למה", "אינו", "מבטלה", "אמרו", "להן", "אילו", "לדבר", "שאין", "צורך", "לעולם", "בו", "היו", "עובדין", "היה", "מבטלו", "הרי", "הן", "עובדין", "לחמה", "וללבנה", "ולכוכבים", "ולמזלות", "יאבד", "עולמו", "מפני", "השוטים"]
def paragraph13 : List String := ["אמרו", "להן", "א\"כ", "יאבד", "דבר", "שאין", "צורך", "לעולם", "בו", "ויניח", "דבר", "שצורך", "העולם", "בו", "אמרו", "להן", "אף", "אנו", "מחזיקין", "ידי", "עובדיהן", "של", "אלו", "שאומרים", "תדעו", "שהן", "אלוהות", "שהרי", "הן", "לא", "בטלו:"]
def paragraph14 : List String := ["גמ׳", "ת\"ר", "שאלו", "פלוסופין", "את", "הזקנים", "ברומי", "אם", "אלהיכם", "אין", "רצונו", "בעבודת", "כוכבים", "מפני", "מה", "אינו", "מבטלה", "אמרו", "להם", "אילו", "לדבר", "שאין", "העולם", "צורך", "לו", "היו", "עובדין", "הרי", "הוא", "מבטלה", "הרי", "הן", "עובדין", "לחמה", "וללבנה", "ולכוכבים", "ולמזלות", "יאבד", "עולם", "מפני", "השוטים", "אלא", "עולם", "כמנהגו", "נוהג", "ושוטים", "שקלקלו", "עתידין", "ליתן", "את", "הדין"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
def boundAt (step index : Nat) := index = 0 ∨ index = step
def selective (needed : Bool) := needed
def confirmsSurvival (keeps : Bool → Bool) := keeps true = true ∧ keeps false = false

theorem textualCase (n k : Nat) :
    ((words.drop 21).take 6 = ["אף", "שביעית", "תופסת", "את", "דמיה", "ואסורה"] ∧
     (words.drop 43).take 3 = ["תהיה", "בהוייתה", "תהא"] ∧
     (words.drop 48).take 4 = ["לקח", "בפירות", "שביעית", "בשר"] ∧
     (words.drop 56).take 3 = ["לקח", "בבשר", "דגים"] ∧
     (words.drop 63).take 2 = ["בדגים", "יין"] ∧
     (words.drop 69).take 2 = ["ביין", "שמן"] ∧
     (words.drop 77).take 7 = ["אחרון", "אחרון", "נתפס", "בשביעית", "ופרי", "עצמו", "אסור"] ∧
     (words.drop 86).take 5 = ["שני", "כתובין", "הבאין", "כאחד", "מלמדין"]) ∧
    ((boundAt 4 0 ∧ boundAt 4 4 ∧ ¬ boundAt 4 1 ∧ ¬ boundAt 4 2 ∧ ¬ boundAt 4 3) ∧ (0 < n → n ≤ k → ¬ boundAt (k+1) n)) := by
  refine ⟨by decide, ?_⟩
  unfold boundAt
  omega

theorem consequence  :
    ((words.drop 95).take 4 = ["שאלו", "את", "הזקנים", "ברומי"] ∧
     (words.drop 122).take 4 = ["לחמה", "וללבנה", "ולכוכבים", "ולמזלות"] ∧
     (words.drop 133).take 6 = ["יאבד", "דבר", "שאין", "צורך", "לעולם", "בו"] ∧
     (words.drop 157).take 4 = ["שהרי", "הן", "לא", "בטלו:"] ∧
     (words.drop 203).take 9 = ["עולם", "כמנהגו", "נוהג", "ושוטים", "שקלקלו", "עתידין", "ליתן", "את", "הדין"]) ∧
    (confirmsSurvival selective ∧ ¬ confirmsSurvival (fun _ => true) ∧ selective true ≠ false) := by
  refine ⟨by decide, ?_⟩
  simp [confirmsSurvival, selective]

end Talmud.SuccessiveExchangesAndTheRomanQuestion
