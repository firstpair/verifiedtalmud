import VerifiedTalmud.Catalog
/-! 11b:18–20, 11b:21, 11b:22–23, 11b:24. For Rav Ashi’s classroom concern suppose desire exists when the object is present. Compare the two accounts of whether it persists in absence. They separate just in that latter situation. This records the text’s rationale for limiting the inference. Count pupils alone. The preceding topic permits up to two pupils while creation permits just one. Neither model concerns the separate exception for discussion of the chariot. The opening days are included. The next page separately applies the verse to Adam. Index creation days from one with day six as the human reference point. Show exactly what would be lost by a start at six. Read above and below as beyond the spatial span. Combine the earlier and later limits in one temporal predicate. Passing just one test never suffices and each is necessary. -/
namespace Talmud.TheLimitsOfTheLesson
open Catalog

def paragraph18 : List String := ["אי", "הכי", "כל", "התורה", "נמי"]
def paragraph19 : List String := ["עריות", "שאני", "דאמר", "מר", "גזל", "ועריות", "נפשו", "מחמדתן", "ומתאוה", "להם"]
def paragraph20 : List String := ["אי", "הכי", "גזל", "נמי", "עריות", "בין", "בפניו", "בין", "שלא", "בפניו", "נפיש", "יצריה", "גזל", "בפניו", "נפיש", "יצריה", "שלא", "בפניו", "לא", "נפיש", "יצריה:"]
def paragraph21 : List String := ["ולא", "במעשה", "בראשית", "בשנים:", "מנא", "הני", "מילי", "דתנו", "רבנן", "(דברים", "ד,", "לב)", "כי", "שאל", "נא", "לימים", "ראשונים", "יחיד", "שואל", "ואין", "שנים", "שואלין"]
def paragraph22 : List String := ["יכול", "ישאל", "אדם", "קודם", "שנברא", "העולם", "ת\"ל", "(דברים", "ד,", "לב)", "למן", "היום", "אשר", "ברא", "אלהים", "אדם", "על", "הארץ"]
def paragraph23 : List String := ["יכול", "לא", "ישאל", "אדם", "מששת", "ימי", "בראשית", "ת\"ל", "לימים", "ראשונים", "אשר", "היו", "לפניך"]
def paragraph24 : List String := ["יכול", "ישאל", "אדם", "מה", "למעלה", "ומה", "למטה", "מה", "לפנים", "ומה", "לאחור", "ת\"ל", "(דברים", "ד,", "לב)", "ולמקצה", "השמים", "ועד", "קצה", "השמים", "מלמקצה", "השמים", "ועד", "קצה", "השמים", "אתה", "שואל", "ואין", "אתה", "שואל", "מה", "למעלה", "מה", "למטה", "מה", "לפנים", "מה", "לאחור"]
def context11bp16 : List String := ["אלא", "אמר", "רב", "אשי", "מאי", "אין", "דורשין", "בעריות", "בשלשה", "אין", "דורשין", "בסתרי", "עריות", "(בשלשה)"]
def context11bp17 : List String := ["מ\"ט", "סברא", "הוא", "בי", "תרי", "כי", "יתבי", "קמי", "רבייהו", "חד", "שקיל", "וטרי", "בהדי", "רביה", "ואידך", "מצלי", "אודניה", "לגמרא", "תלתא", "חד", "שקיל", "וטרי", "בהדי", "רביה", "והנך", "תרי", "שקלו", "וטרו", "בהדי", "הדדי", "ולא", "ידעי", "מאי", "קאמר", "רבייהו", "ואתו", "למישרי", "איסורא", "בעריות"]
def context11bp6 : List String := ["מתני׳", "אין", "דורשין", "בעריות", "בשלשה", "ולא", "במעשה", "בראשית", "בשנים", "ולא", "במרכבה", "ביחיד", "אלא", "אם", "כן", "היה", "חכם", "ומבין", "מדעתו"]
def context12ap1 : List String := ["השתא", "דנפקא", "ליה", "מלמקצה", "השמים", "ועד", "קצה", "השמים", "למן", "היום", "אשר", "ברא", "אלהים", "אדם", "על", "הארץ", "למה", "לי"]
def context12ap2 : List String := ["כדר'", "אלעזר", "דאמר", "רבי", "אלעזר", "אדם", "הראשון", "מן", "הארץ", "עד", "לרקיע", "שנאמר", "למן", "היום", "אשר", "ברא", "אלהים", "אדם", "על", "הארץ", "וכיון", "שסרח", "הניח", "הקב\"ה", "ידיו", "עליו", "ומיעטו", "שנאמר", "(תהלים", "קלט,", "ה)", "אחור", "וקדם", "צרתני", "ותשת", "עלי", "כפך"]
def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24

def risk (present absent persists : Bool) := present && (persists || !absent)
def lesson (creation : Bool) (n : Nat) := 1 ≤ n ∧ n ≤ if creation then 1 else 2
def inBounds (afterStart inside : Bool) := afterStart && inside

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context11bp16.drop 2).take 2 = ["רב", "אשי"]) else
  if p = «adam» then decide ((words.drop 71).take 5 = ["ברא", "אלהים", "אדם", "על", "הארץ"]) else
  false

theorem differentScope (absent : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context11bp17.drop 18).take 6 = ["תלתא", "חד", "שקיל", "וטרי", "בהדי", "רביה"] ∧
     (words.drop 0).take 5 = ["אי", "הכי", "כל", "התורה", "נמי"] ∧
     (words.drop 9).take 6 = ["גזל", "ועריות", "נפשו", "מחמדתן", "ומתאוה", "להם"] ∧
     (words.drop 27).take 9 = ["גזל", "בפניו", "נפיש", "יצריה", "שלא", "בפניו", "לא", "נפיש", "יצריה:"]) ∧
    (risk true absent true ≠ risk true absent false ↔ absent = true) := by
  refine ⟨by decide, ?_⟩
  cases absent <;> decide

theorem questioners (n : Nat) :
    (inPassage «rav-ashi» = true ∧
     (context11bp6.drop 5).take 4 = ["ולא", "במעשה", "בראשית", "בשנים"] ∧
     (words.drop 53).take 5 = ["יחיד", "שואל", "ואין", "שנים", "שואלין"]) ∧
    ((lesson false n ∧ ¬ lesson true n) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  simp [lesson]
  omega

theorem firstDays (day : Nat) :
    (inPassage «adam» = true ∧
     (context12ap2.drop 5).take 2 = ["אדם", "הראשון"] ∧
     (context12ap1.drop 8).take 10 = ["למן", "היום", "אשר", "ברא", "אלהים", "אדם", "על", "הארץ", "למה", "לי"] ∧
     (words.drop 61).take 3 = ["קודם", "שנברא", "העולם"] ∧
     (words.drop 80).take 3 = ["מששת", "ימי", "בראשית"]) ∧
    (1 ≤ day → ((day ≤ 6 ∧ ¬ (6 ≤ day ∧ day ≤ 6)) ↔ day = 1 ∨ day = 2 ∨ day = 3 ∨ day = 4 ∨ day = 5)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem twoBounds (t s : Bool) :
    ((context12ap1.drop 8).take 10 = ["למן", "היום", "אשר", "ברא", "אלהים", "אדם", "על", "הארץ", "למה", "לי"] ∧
     (words.drop 104).take 5 = ["ולמקצה", "השמים", "ועד", "קצה", "השמים"] ∧
     (words.drop 116).take 11 = ["ואין", "אתה", "שואל", "מה", "למעלה", "מה", "למטה", "מה", "לפנים", "מה", "לאחור"]) ∧
    ((inBounds t s = true ↔ t = true ∧ s = true) ∧ (inBounds t true ≠ inBounds t false ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.TheLimitsOfTheLesson
