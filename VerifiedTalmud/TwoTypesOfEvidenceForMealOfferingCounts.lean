import VerifiedTalmud.Catalog
/-! 76a:6–15. For Rabbi Yehuda’s general rule count the six stated comparisons to thanks loaves against four to showbread. Exactly one additional mark for showbread would still leave a strict lead for ten. Ties make no claim about actual practice. Assume the High Priest’s griddle cakes may serve as a source. Eight marks now favor twelve against six for ten. Giving priority to an ordinary donor as the precedent changes the result. -/
namespace Talmud.TwoTypesOfEvidenceForMealOfferingCounts
open Catalog

def paragraph6 : List String := ["כל", "המנחות", "דבאות", "עשר", "עשר", "מנלן", "גמר", "מלחמי", "תודה", "מה", "להלן", "עשר", "אף", "כאן", "עשר", "ולילף", "מלחם", "הפנים", "מה", "להלן", "שתים", "עשרה", "אף", "כאן", "שתים", "עשרה"]
def paragraph7 : List String := ["מסתברא", "מלחמי", "תודה", "הוה", "ליה", "למילף", "שכן", "יחיד", "המתנדב", "שמן", "נפסל", "שלא", "בשבת", "ושלא", "בטומאה"]
def paragraph8 : List String := ["אדרבה", "מלחם", "הפנים", "הוה", "ליה", "למילף", "שכן", "הקדש", "ולבונה", "מצה", "ועצם"]
def paragraph9 : List String := ["הנך", "נפישן"]
def paragraph10 : List String := ["ואי", "סבירא", "לן", "דבר", "הלמד", "בגזירה", "שוה", "חוזר", "ומלמד", "בבנין", "אב", "נילף", "מחביתי", "כהן", "גדול", "מה", "להלן", "שתים", "עשרה", "אף", "כאן", "שתים", "עשרה"]
def paragraph11 : List String := ["מסתברא", "מלחמי", "תודה", "הוה", "ליה", "למילף", "שכן", "הדיוט", "שהתנדב", "חצאין"]
def paragraph12 : List String := ["לפיגול", "שלא", "בשבת", "ושלא", "בטומאה"]
def paragraph13 : List String := ["אדרבה", "מחביתי", "כוהן", "גדול", "הוי", "ליה", "למילף", "שכן", "עשרון", "כלי", "הקדש", "ולבונה"]
def paragraph14 : List String := ["מצה", "ועצם", "הגשה", "ואישים", "והני", "נפישן"]
def paragraph15 : List String := ["הדיוט", "מהדיוט", "עדיף", "ליה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
def context76ap1 : List String := ["מתני׳", "כל", "המנחות", "טעונות", "שלש", "מאות", "שיפה", "וחמש", "מאות", "בעיטה", "שיפה", "ובעיטה", "בחיטין", "ור'", "יוסי", "אומר", "בבצק", "כל", "המנחות", "באות", "עשר", "עשר", "חוץ", "מלחם", "הפנים", "וחביתי", "כהן", "גדול", "שהם", "באות", "שתים", "עשרה", "דברי", "רבי", "יהודה", "רבי", "מאיר", "אומר", "כולם", "באות", "שתים", "עשרה", "חוץ", "מחלות", "תודה", "ונזירות", "שהן", "באות", "עשר", "עשר:"]
def loaves (favorOrdinary : Bool) (thankCount otherCount : Nat) :=
  if favorOrdinary || decide (thankCount > otherCount) then 10 else 12
def firstMarks := ["יחיד","המתנדב","שמן","נפסל","שלא בשבת","שלא בטומאה"]
def showbread := ["הקדש","לבונה","מצה","עצם"]
def secondMarks := ["הדיוט","התנדב","חצאין","פיגול","שלא בשבת","שלא בטומאה"]
def griddle := ["עשרון","כלי","הקדש","לבונה","מצה","עצם","הגשה","אישים"]
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context76ap1.drop 32).take 3 = ["דברי", "רבי", "יהודה"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["כל", "המנחות", "דבאות", "עשר", "עשר", "מנלן"] ∧
     (words.drop 15).take 3 = ["ולילף", "מלחם", "הפנים"] ∧
     (words.drop 32).take 9 = ["שכן", "יחיד", "המתנדב", "שמן", "נפסל", "שלא", "בשבת", "ושלא", "בטומאה"] ∧
     (words.drop 47).take 5 = ["שכן", "הקדש", "ולבונה", "מצה", "ועצם"] ∧
     (words.drop 52).take 2 = ["הנך", "נפישן"]) ∧
    ((loaves false firstMarks.length (showbread.length+k) = 10 ↔ k < 2)) := by
  refine ⟨by decide, ?_⟩
  simp [loaves, firstMarks, showbread] <;> omega

theorem consequence (prefer : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 57).take 8 = ["דבר", "הלמד", "בגזירה", "שוה", "חוזר", "ומלמד", "בבנין", "אב"] ∧
     (words.drop 65).take 4 = ["נילף", "מחביתי", "כהן", "גדול"] ∧
     (words.drop 83).take 4 = ["שכן", "הדיוט", "שהתנדב", "חצאין"] ∧
     (words.drop 87).take 5 = ["לפיגול", "שלא", "בשבת", "ושלא", "בטומאה"] ∧
     (words.drop 99).take 5 = ["שכן", "עשרון", "כלי", "הקדש", "ולבונה"] ∧
     (words.drop 104).take 6 = ["מצה", "ועצם", "הגשה", "ואישים", "והני", "נפישן"] ∧
     (words.drop 110).take 4 = ["הדיוט", "מהדיוט", "עדיף", "ליה"]) ∧
    (secondMarks.length < griddle.length ∧ (loaves prefer secondMarks.length griddle.length = 10 ↔ prefer = true)) := by
  refine ⟨by decide, ?_⟩
  cases prefer <;> decide

end Talmud.TwoTypesOfEvidenceForMealOfferingCounts
