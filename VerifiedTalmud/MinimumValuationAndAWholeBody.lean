import VerifiedTalmud.Catalog
import VerifiedTalmud.WhoCanVowAndWhoCanBeValued
/-! 4b:1, 4b:2–3, 4b:4–5, 4b:6–8, 4b:9, 4b:26–27, 4b:28. For the two adult classes here the inclusive word allows all four combinations of person making the vow and person valued. Amounts may differ. Use the independence proved for 2a. A qualifying subject may carry a fixed valuation even when a market assessment returns zero. In the reverse example the baraita requires certainty for assignment to a fixed class, yet allows a monetary assessment. Assume the standard schedule. Three shekels is attained and no admitted amount is smaller. The alternative fifty exceeds this minimum. Separate the means-tested minimum from the least standard valuation. Model Rava’s distinction at this stage for valuation by a vital part. The maintenance case reaches the whole, while the cited altar purchase example is treated by the part. Rav Pappa earlier notes its separate market. The challenge compares the altar rule with consecration of a limb. On 5a a vital limb prompts extension, so the purpose distinction alone cannot explain the head. -/
namespace Talmud.MinimumValuationAndAWholeBody
open Catalog

def paragraph1 : List String := ["אין", "לי", "אלא", "איש", "שהעריך", "בין", "איש", "בין", "אשה", "אשה", "שהעריכה", "איש", "אשה", "שהעריכה", "אשה", "מנין", "ת\"ל", "נפשות"]
def paragraph2 : List String := ["ד\"א", "נפשות", "לרבות", "מנוול", "ומוכה", "שחין"]
def paragraph3 : List String := ["שיכול", "נדר", "בערכך", "כל", "שישנו", "בדמים", "ישנו", "בערכין", "וכל", "שאינו", "בדמים", "אינו", "בערכין", "ת\"ל", "נפשות"]
def paragraph4 : List String := ["(ויקרא", "כז,", "ג)", "והיה", "ערכך", "לרבות", "טומטום", "ואנדרוגינוס", "לדמים", "שיכול", "נדר", "בערכך", "כל", "שישנו", "בערכין", "ישנו", "בדמים", "וכל", "שאינו", "בערכין", "אינו", "בדמים", "תלמוד", "לומר", "והיה", "ערכך"]
def paragraph5 : List String := ["הזכר", "זכר", "ולא", "טומטום", "ואנדרוגינוס", "יכול", "לא", "יהו", "בערך", "איש", "אבל", "יהיו", "בערך", "אשה", "ת\"ל", "והיה", "ערכך", "הזכר", "ואם", "נקבה", "היא", "זכר", "ודאי", "נקבה", "ודאית", "ולא", "טומטום", "ואנדרוגינוס"]
def paragraph6 : List String := ["אמר", "מר", "בערכך", "לרבות", "ערך", "סתום", "מאי", "ערך", "סתום"]
def paragraph7 : List String := ["דתניא", "האומר", "ערך", "סתום", "עלי", "נותן", "כפחות", "שבערכין", "וכמה", "פחות", "שבערכין", "שלשת", "שקלים"]
def paragraph8 : List String := ["ואימא", "חמשים", "תפשתה", "מרובה", "לא", "תפשתה", "תפשתה", "מועט", "תפשתה"]
def paragraph9 : List String := ["ואימא", "שקל", "דכתיב", "(ויקרא", "כז,", "כה)", "וכל", "ערכך", "יהיה", "בשקל", "הקודש", "ההוא", "בהשג", "יד", "הוא", "דכתיב"]
def paragraph26 : List String := ["והא", "חמור", "ופרה", "ליתנהו", "בערכין", "ואין", "נידון", "בכבודו", "וליטעמיך", "תיקשי", "לך", "עבד", "דאיתיה", "בערכין", "ואין", "נידון", "בכבודו"]
def paragraph27 : List String := ["אלא", "לא", "קשיא", "הא", "בקדשי", "מזבח", "הא", "בקדשי", "בדק", "הבית"]
def paragraph28 : List String := ["במאי", "אוקימתה", "בקדשי", "מזבח", "אימא", "סיפא", "ולא", "עוד", "אלא", "אפי'", "אמר", "ראש", "פרה", "זו", "הקדש", "אין", "להקדש", "אלא", "ראשה", "אמאי", "תפשוט", "קדושה", "בכולה", "מי", "לא", "תניא", "האומר"]
def context4bp24 : List String := ["א\"ל", "אביי", "ודלא", "איתיה", "בערכין", "מי", "נידון", "בכבודו", "והתניא", "ראש", "עבד", "זה", "הקדש", "הוא", "והקדש", "שותפין", "בו", "ראש", "עבד", "מכור", "לך", "משמנין", "ביניהם", "ראש", "חמור", "זה", "הקדש", "הוא", "והקדש", "שותפין", "בו", "ראש", "חמור", "מכור", "לך", "משמנין", "ביניהם"]
def context4bp22 : List String := ["אמר", "רבא", "לומר", "שנידון", "בכבודו"]
def context4bp25 : List String := ["ראש", "פרה", "מכור", "לך", "לא", "מכר", "אלא", "ראשה", "של", "פרה", "ולא", "עוד", "אלא", "אפילו", "ראש", "פרה", "הקדש", "אין", "להקדש", "אלא", "ראשה", "וא\"ר", "פפא", "דהא", "מזדבן", "רישא", "דתורא", "בבי", "טבחא"]
def context5ap1 : List String := ["רגלה", "של", "זו", "עולה", "יכול", "תהא", "כולה", "עולה", "תלמוד", "לומר", "(ויקרא", "כז,", "ט)", "כל", "אשר", "יתן", "ממנו", "לה'", "יהיה", "קדש", "ממנו", "קודש", "ולא", "כולה", "קודש"]
def context5ap4 : List String := ["ואפילו", "למ\"ד", "אין", "כולה", "עולה", "הני", "מילי", "דאקדיש", "דבר", "שאין", "הנשמה", "תלויה", "בו", "אבל", "דבר", "שהנשמה", "תלויה", "בו", "קדשה", "כולה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph26 ++ paragraph27 ++ paragraph28

def participates (_man _targetMan : Bool) := true
def amounts (fixed price : Bool) := (WhoCanVowAndWhoCanBeValued.assessed fixed price,price)
def leastStandard := 3
def allowedAmount (means : Bool) (n : Nat) := decide ((if means then 1 else leastStandard) ≤ n)
def whole (maintenance vital : Bool) := maintenance && vital

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context4bp24.drop 0).take 2 = ["א\"ל", "אביי"]) else
  if p = «rava» then decide ((context4bp22.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-pappa» then decide ((context4bp25.drop 21).take 2 = ["וא\"ר", "פפא"]) else
  false

theorem personalScope (man target : Bool) :
    ((words.drop 9).take 9 = ["אשה", "שהעריכה", "איש", "אשה", "שהעריכה", "אשה", "מנין", "ת\"ל", "נפשות"]) ∧
    (participates man target = true) := by
  refine ⟨by decide, ?_⟩
  cases man <;> cases target <;> decide

theorem firstDirection (price : Bool) :
    ((words.drop 20).take 4 = ["לרבות", "מנוול", "ומוכה", "שחין"] ∧
     (words.drop 32).take 5 = ["וכל", "שאינו", "בדמים", "אינו", "בערכין"]) ∧
    (amounts true price = (true,price)) := by
  refine ⟨by decide, ?_⟩
  cases price <;> decide

theorem converse :
    ((words.drop 44).take 4 = ["לרבות", "טומטום", "ואנדרוגינוס", "לדמים"] ∧
     (words.drop 86).take 4 = ["זכר", "ודאי", "נקבה", "ודאית"]) ∧
    (amounts false true = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem minimum (n : Nat) :
    ((words.drop 99).take 3 = ["מאי", "ערך", "סתום"] ∧
     (words.drop 113).take 2 = ["שלשת", "שקלים"] ∧
     (words.drop 115).take 2 = ["ואימא", "חמשים"]) ∧
    (allowedAmount false 3 = true ∧ 3 < 50 ∧ (allowedAmount false n = true → 3 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  simp [allowedAmount,leastStandard]

theorem means :
    ((words.drop 124).take 2 = ["ואימא", "שקל"] ∧
     (words.drop 135).take 5 = ["ההוא", "בהשג", "יד", "הוא", "דכתיב"]) ∧
    (allowedAmount true 1 = true ∧ allowedAmount false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem purpose :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 149).take 5 = ["תיקשי", "לך", "עבד", "דאיתיה", "בערכין"] ∧
     (words.drop 160).take 7 = ["הא", "בקדשי", "מזבח", "הא", "בקדשי", "בדק", "הבית"]) ∧
    (whole true true = true ∧ whole false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem challenge :
    (inPassage «rav-pappa» = true ∧
     (context5ap1.drop 0).take 4 = ["רגלה", "של", "זו", "עולה"] ∧
     (context5ap4.drop 13).take 7 = ["אבל", "דבר", "שהנשמה", "תלויה", "בו", "קדשה", "כולה"] ∧
     (words.drop 182).take 4 = ["אין", "להקדש", "אלא", "ראשה"] ∧
     (words.drop 186).take 4 = ["אמאי", "תפשוט", "קדושה", "בכולה"]) ∧
    (whole false true ≠ true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinimumValuationAndAWholeBody
