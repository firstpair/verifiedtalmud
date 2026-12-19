import VerifiedTalmud.Catalog
/-! 56b:6–11. Use the baraita’s two-day schedule through daylight on day three. The text rejects both extending consumption past the second day and burning immediately at its close. For otherwise qualified diners the firstborn adds priesthood to the tithe conditions. At night before midnight the Paschal requirement still depends on registration and roasting. -/
namespace Talmud.ThirdNightAndPaschalLimits
open Catalog

def paragraph6 : List String := ["ת\"ר", "יכול", "יהו", "נאכלין", "לאור", "שלישי", "ודין", "הוא", "זבחים", "נאכלין", "ליום", "אחד", "וזבחים", "נאכלין", "לשני", "ימים", "מה", "זבחים", "הנאכלין", "ליום", "אחד", "לילה", "אחריהן", "אף", "זבחים", "הנאכלין", "לשני", "ימים", "לילה", "אחריהן"]
def paragraph7 : List String := ["תלמוד", "לומר", "(ויקרא", "יט,", "ו)", "והנותר", "עד", "יום", "בעוד", "יום", "הוא", "נאכל", "ואינו", "נאכל", "לאור", "שלישי"]
def paragraph8 : List String := ["יכול", "ישרף", "מיד", "ודין", "הוא", "זבחים", "נאכלין", "ליום", "אחד", "וזבחים", "נאכלין", "לשני", "ימים", "מה", "זבחים", "הנאכלין", "ליום", "אחד", "תיכף", "לאכילה", "שריפה", "אף", "זבחים", "הנאכלין", "לשני", "ימים", "תיכף", "לאכילה", "שריפה"]
def paragraph9 : List String := ["ת\"ל", "(ויקרא", "יט,", "ז)", "ביום", "השלישי", "באש", "ישרף", "ביום", "אתה", "שורפו", "ואי", "אתה", "שורפו", "בלילה:"]
def paragraph10 : List String := ["מתני׳", "הבכור", "והמעשר", "והפסח", "קדשים", "קלים", "שחיטתן", "בכל", "מקום", "בעזרה", "ודמן", "טעון", "מתנה", "אחת", "ובלבד", "שיתן", "כנגד", "היסוד"]
def paragraph11 : List String := ["שינה", "באכילתן", "הבכור", "נאכל", "לכהנים", "והמעשר", "לכל", "אדם", "ונאכלין", "בכל", "העיר", "בכל", "מאכל", "לשני", "ימים", "ולילה", "אחד", "הפסח", "אינו", "נאכל", "אלא", "בלילה", "ואינו", "נאכל", "אלא", "עד", "חצות", "ואינו", "נאכל", "אלא", "למנויו", "ואינו", "נאכל", "אלא", "צלי:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
inductive Time where
  | firstDay | firstNight | secondDay | thirdNight | thirdDay
  deriving DecidableEq
def eat (t : Time) := t != .thirdNight && t != .thirdDay
def burn (t : Time) := t == .thirdDay
def paschal (night early registered roasted : Bool) := night && early && registered && roasted
def ordinary (firstborn priest : Bool) := !firstborn || priest

theorem textualCase (t : Time) :
    ((words.drop 1).take 5 = ["יכול", "יהו", "נאכלין", "לאור", "שלישי"] ∧
     (words.drop 42).take 4 = ["ואינו", "נאכל", "לאור", "שלישי"] ∧
     (words.drop 46).take 3 = ["יכול", "ישרף", "מיד"] ∧
     (words.drop 83).take 7 = ["ביום", "אתה", "שורפו", "ואי", "אתה", "שורפו", "בלילה:"]) ∧
    ((eat t = false ∧ burn t = false ↔ t = .thirdNight) ∧ ¬(eat t = true ∧ burn t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (priest group roast : Bool) :
    ((words.drop 91).take 5 = ["הבכור", "והמעשר", "והפסח", "קדשים", "קלים"] ∧
     (words.drop 102).take 2 = ["מתנה", "אחת"] ∧
     (words.drop 110).take 6 = ["הבכור", "נאכל", "לכהנים", "והמעשר", "לכל", "אדם"] ∧
     (words.drop 125).take 18 = ["הפסח", "אינו", "נאכל", "אלא", "בלילה", "ואינו", "נאכל", "אלא", "עד", "חצות", "ואינו", "נאכל", "אלא", "למנויו", "ואינו", "נאכל", "אלא", "צלי:"]) ∧
    ((ordinary true priest ≠ ordinary false priest ↔ priest = false) ∧ (paschal true true group roast = true ↔ group = true ∧ roast = true)) := by
  refine ⟨by decide, ?_⟩
  cases priest <;> cases group <;> cases roast <;> decide

end Talmud.ThirdNightAndPaschalLimits
