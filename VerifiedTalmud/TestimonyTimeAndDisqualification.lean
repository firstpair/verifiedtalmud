import VerifiedTalmud.Catalog
/-! 73a:8–20. Under Abaye’s retroactive reading distinguish the time of testimony from the later order of refutation. Take the earliest disqualification date across both refuted reports. The second can count as delivered by qualified witnesses only at the same initial instant. Collapse simultaneous testimony into a single time. When only the slaughter report falls, keep the double and triple shares for the surviving-theft case, and use zero as a marker outside it. Rabbi Yosei’s linked account requires both joinder and retroactivity. Relaxing either can reproduce the other outcome. This explains the rival reading at 73b without equating the tannaim with Abaye and Rava. -/
namespace Talmud.TestimonyTimeAndDisqualification
open Catalog

def paragraph8 : List String := ["אמרי", "הכא", "במאי", "עסקינן", "כגון", "שהוזמו", "על", "הטביחה", "תחילה"]
def paragraph9 : List String := ["אמרי", "סוף", "סוף", "כי", "הדרי", "מיתזמי", "אגניבה", "איגלאי", "מילתא", "דכי", "אסהדו", "אטביחה", "פסולין", "הוו", "אמאי", "משלמי", "אטביחה"]
def paragraph10 : List String := ["והלכתא", "שהעידו", "בבת", "אחת", "והוזמו"]
def paragraph11 : List String := ["לימא", "כתנאי", "היו", "שנים", "מעידין", "אותו", "שגנב", "והן", "מעידין", "אותו", "שטבח", "והוזמו", "על", "הגניבה", "עדות", "שבטלה", "מקצתה", "בטלה", "כולה"]
def paragraph12 : List String := ["הוזמו", "על", "הטביחה", "הוא", "משלם", "תשלומי", "כפל", "והן", "משלמין", "תשלומי", "שלשה"]
def paragraph13 : List String := ["א\"ר", "יוסי", "בד\"א", "בשתי", "עדיות", "אבל", "בעדות", "אחת", "עדות", "שבטלה", "מקצתה", "בטלה", "כולה"]
def paragraph14 : List String := ["מאי", "בשתי", "עדיות", "ומאי", "בעדות", "אחת", "אילימא", "בשתי", "עדיות", "בשתי", "עדיות", "ממש", "בשתי", "כתות", "בעדות", "אחת", "בכת", "אחת", "בזה", "אחר", "זה"]
def paragraph15 : List String := ["וא\"ר", "יוסי", "בעדות", "אחת", "בכת", "אחת", "בזה", "אחר", "זה", "כי", "מסהדי", "אגניבה", "והדר", "מסהדי", "אטביחה", "כי", "מתזמי", "אטביחה", "עדות", "שבטלה", "מקצתה", "בטלה", "כולה", "ואיתזמו", "להו", "אגניבה", "מהיכא", "תיתי", "הך"]
def paragraph16 : List String := ["אלא", "לאו", "בשתי", "עדיות", "בעדות", "אחת", "כעין", "שתי", "עדיות", "ומאי", "נינהו", "כת", "אחת", "בזה", "אחר", "זה", "אבל", "בעדות", "אחת", "בבת", "אחת", "לא"]
def paragraph17 : List String := ["וסברוה", "דכולי", "עלמא", "תוך", "כדי", "דיבור", "כדיבור", "דמי"]
def paragraph18 : List String := ["מאי", "לאו", "בהא", "קמיפלגי", "דרבנן", "סברי", "מכאן", "ולהבא", "הוא", "נפסל", "וכיון", "דמההיא", "שעתא", "קא", "מיתזמי", "אטביחה", "דקא", "מיתזמי", "איתזום", "אגניבה", "דלא", "מיתזמי", "לא", "איתזום"]
def paragraph19 : List String := ["ר'", "יוסי", "סבר", "למפרע", "הוא", "נפסל", "וכיון", "דמיד", "כי", "אסהידו", "הוא", "דמיפסלי", "כי", "איתזמו", "להו", "אטביחה", "איתזמו", "להו", "נמי", "אגניבה", "דהא", "תוך", "כדי", "דיבור", "כדיבור", "דמי"]
def paragraph20 : List String := ["אמרי", "אי", "תוך", "כדי", "דיבור", "כדיבור", "דמי", "דכולי", "עלמא", "למפרע", "הוא", "נפסל", "אלא", "הכא", "בתוך", "כדי", "דיבור", "כדיבור", "דמי", "קא", "מיפלגי", "רבנן", "סברי", "תוך", "כדי", "דיבור"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
def context73ap4 : List String := ["אמר", "רבי", "ירמיה", "מדפתי", "עבד", "רב", "פפא", "עובדא", "כוותיה", "דרבא", "רב", "אשי", "אמר", "הלכתא", "כוותיה", "דאביי", "והלכתא", "כוותיה", "דאביי", "ביע\"ל", "קג\"ם:"]
def context73ap13 : List String := ["א\"ר", "יוסי", "בד\"א", "בשתי", "עדיות", "אבל", "בעדות", "אחת", "עדות", "שבטלה", "מקצתה", "בטלה", "כולה"]
def context73ap5 : List String := ["תנן", "גנב", "על", "פי", "שנים", "וטבח", "ומכר", "על", "פיהם", "ונמצאו", "זוממין", "משלמין", "את", "הכל"]
def context73bp1 : List String := ["לאו", "כדיבור", "דמי", "ורבי", "יוסי", "סבר", "תוך", "כדי", "דיבור", "כדיבור", "דמי"]
def cutoff (first later : Nat) (slaughterFirst : Bool) :=
  if slaughterFirst then min later first else min first later
def validLater (first later : Nat) (slaughterFirst : Bool) :=
  later ≤ cutoff first later slaughterFirst
def losesTheft (theftRefuted slaughterRefuted joined retroactive : Bool) :=
  theftRefuted || (slaughterRefuted && joined && retroactive)
def shares (theftLost : Bool) : Nat × Nat :=
  if theftLost then (0,0) else (2,3)
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context73ap4.drop 15).take 1 = ["דאביי"]) else
  if p = «rava» then decide ((context73ap4.drop 9).take 1 = ["דרבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context73ap13.drop 0).take 2 = ["א\"ר", "יוסי"]) else
  false

theorem textualCase (first later : Nat) (order : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 5 = ["כגון", "שהוזמו", "על", "הטביחה", "תחילה"] ∧
     (words.drop 12).take 6 = ["כי", "הדרי", "מיתזמי", "אגניבה", "איגלאי", "מילתא"] ∧
     (words.drop 21).take 5 = ["פסולין", "הוו", "אמאי", "משלמי", "אטביחה"] ∧
     (words.drop 27).take 4 = ["שהעידו", "בבת", "אחת", "והוזמו"]) ∧
    (((context73ap5.drop 9).take 5 = ["ונמצאו", "זוממין", "משלמין", "את", "הכל"]) ∧ (first ≤ later → (validLater first later order ↔ later = first) ∧ (validLater first later order ↔ validLater first later (!order)))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  cases order <;> simp [validLater, cutoff] <;> omega

theorem consequence (j r : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 2 = ["לימא", "כתנאי"] ∧
     (words.drop 42).take 8 = ["והוזמו", "על", "הגניבה", "עדות", "שבטלה", "מקצתה", "בטלה", "כולה"] ∧
     (words.drop 50).take 11 = ["הוזמו", "על", "הטביחה", "הוא", "משלם", "תשלומי", "כפל", "והן", "משלמין", "תשלומי", "שלשה"] ∧
     (words.drop 61).take 5 = ["א\"ר", "יוסי", "בד\"א", "בשתי", "עדיות"] ∧
     (words.drop 86).take 9 = ["בשתי", "כתות", "בעדות", "אחת", "בכת", "אחת", "בזה", "אחר", "זה"] ∧
     (words.drop 113).take 11 = ["עדות", "שבטלה", "מקצתה", "בטלה", "כולה", "ואיתזמו", "להו", "אגניבה", "מהיכא", "תיתי", "הך"] ∧
     (words.drop 135).take 11 = ["כת", "אחת", "בזה", "אחר", "זה", "אבל", "בעדות", "אחת", "בבת", "אחת", "לא"] ∧
     (words.drop 146).take 8 = ["וסברוה", "דכולי", "עלמא", "תוך", "כדי", "דיבור", "כדיבור", "דמי"] ∧
     (words.drop 158).take 6 = ["דרבנן", "סברי", "מכאן", "ולהבא", "הוא", "נפסל"] ∧
     (words.drop 178).take 6 = ["ר'", "יוסי", "סבר", "למפרע", "הוא", "נפסל"] ∧
     (words.drop 216).take 9 = ["אלא", "הכא", "בתוך", "כדי", "דיבור", "כדיבור", "דמי", "קא", "מיפלגי"]) ∧
    (((context73bp1.drop 0).take 11 = ["לאו", "כדיבור", "דמי", "ורבי", "יוסי", "סבר", "תוך", "כדי", "דיבור", "כדיבור", "דמי"]) ∧ (losesTheft true false j r = true ∧ (shares (losesTheft false true j r) = (2,3) ↔ j = false ∨ r = false) ∧ losesTheft false true j r = losesTheft false true r j)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases j <;> cases r <;> decide

end Talmud.TestimonyTimeAndDisqualification
