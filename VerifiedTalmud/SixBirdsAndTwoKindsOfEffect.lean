import VerifiedTalmud.Catalog
import VerifiedTalmud.ThreePairsAndSuccessiveVows
/-! 68a:1–2, 68a:6, 68a:7, 68a:8. Apply the final stage of the prior count. With one species five additional birds suffice. With two, the extra replacement raises the requirement to six. Model Rabbi Yehoshua’s limited statement by tracking release and credit separately. The contested possibility is a released bird for which the obligation still stands. In the two classes listed here take either a defect arising in sacred service or effective ordinary slaughter to exclude carcass impurity. Ritual validity is tested separately. Within the examples, take absence of a recognized slaughter as given. A defect outside the qualifying sacred service now yields the opposite result. -/
namespace Talmud.SixBirdsAndTwoKindsOfEffect
open Catalog

def paragraph1 : List String := ["צריכה", "שתביא", "עוד", "חמש", "פרידין", "למעלה"]
def paragraph2 : List String := ["ממין", "אחד", "ומב'", "מינין", "תביא", "שש"]
def paragraph6 : List String := ["אימר", "דא\"ר", "יהושע", "לאפוקה", "מידי", "מעילה", "למיסק", "ליה", "לחובה", "מי", "אמר:"]
def paragraph7 : List String := ["מתני׳", "(כל", "הפסולין", "שמלקו", "מליקתן", "פסולה", "ואינו", "מטמא", "בבית", "הבליעה)", "מלק", "בשמאל", "או", "בלילה", "שחט", "חולין", "בפנים", "וקדשים", "בחוץ", "אינן", "מטמאות", "בבית", "הבליעה"]
def paragraph8 : List String := ["מלק", "בסכין", "מלק", "חולין", "בפנים", "וקדשים", "בחוץ"]
def context67bp15 : List String := ["קבעה", "נדרה"]
def context68bp1 : List String := ["תורין", "שלא", "הגיע", "זמנן", "ובני", "יונה", "שעבר", "זמנן", "שיבשה", "גפה", "שניסמית", "עינה", "ושנקטעה", "רגלה", "מטמא", "בבית", "הבליעה"]
def context68bp2 : List String := ["זה", "הכלל", "כל", "שפסולו", "בקודש", "אינו", "מטמא", "בבית", "הבליעה", "לא", "היה", "פסולו", "בקודש", "מטמא", "בבית", "הבליעה:"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph6 ++ paragraph7 ++ paragraph8

open ThreePairsAndSuccessiveVows
def throat (sacredFailure properSlaughter : Bool) := !sacredFailure && !properSlaughter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 14).take 1 = ["יהושע"]) else
  false

theorem lastPairOfCounts (m : Bool) :
    ((context67bp15.drop 0).take 2 = ["קבעה", "נדרה"] ∧
     (words.drop 2).take 4 = ["עוד", "חמש", "פרידין", "למעלה"] ∧
     (words.drop 10).take 2 = ["תביא", "שש"]) ∧
    (extra 2 m = extra 1 m + 2 ∧ (extra 2 m = 6 ↔ m = true) ∧ (extra 2 m = 5 ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem releasedYetOwed (released credit : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 15).take 8 = ["לאפוקה", "מידי", "מעילה", "למיסק", "ליה", "לחובה", "מי", "אמר:"]) ∧
    ((released && !credit) = true ↔ released = true ∧ credit = false) := by
  refine ⟨by decide, ?_⟩
  cases released <;> cases credit <;> decide

theorem defectDuringService (s cut : Bool) :
    ((context68bp2.drop 2).take 7 = ["כל", "שפסולו", "בקודש", "אינו", "מטמא", "בבית", "הבליעה"] ∧
     (words.drop 27).take 6 = ["מליקתן", "פסולה", "ואינו", "מטמא", "בבית", "הבליעה)"] ∧
     (words.drop 33).take 4 = ["מלק", "בשמאל", "או", "בלילה"]) ∧
    (throat s cut = false ↔ s = true ∨ cut = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases cut <;> decide

theorem otherDefects (s : Bool) :
    ((context68bp1.drop 14).take 3 = ["מטמא", "בבית", "הבליעה"] ∧
     (context68bp2.drop 2).take 7 = ["כל", "שפסולו", "בקודש", "אינו", "מטמא", "בבית", "הבליעה"] ∧
     (words.drop 46).take 7 = ["מלק", "בסכין", "מלק", "חולין", "בפנים", "וקדשים", "בחוץ"]) ∧
    (throat s false = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SixBirdsAndTwoKindsOfEffect
