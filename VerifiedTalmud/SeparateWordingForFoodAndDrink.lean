import VerifiedTalmud.Catalog
/-! 23a:12, 23a:15–18. Compare the order explanation with the return to the literal sequence. With food first and both consumed, the second clause narrows the first to food alone. The proposed shorter forms leave ambiguities about chewing or mixing. Use the ensuing conclusion that repetition divides the oath. Compared with a single violation, a difference requires at least two categories. -/
namespace Talmud.SeparateWordingForFoodAndDrink
open Catalog

def paragraph12 : List String := ["אלא", "לעולם", "כדקתני", "ושאני", "הכא", "כיון", "דאמר", "שלא", "אוכל", "והדר", "אמר", "שלא", "אשתה", "גלי", "אדעתיה", "דהך", "אכילה", "דאמר", "אכילה", "גרידתא", "היא"]
def paragraph15 : List String := ["שבועה", "שלא", "אוכל", "ואכל", "פת", "חטין", "כו':", "ודלמא", "למיפטר", "נפשיה", "מאחרנייתא", "קאתי"]
def paragraph16 : List String := ["הוה", "ליה", "למימר", "חטין", "ושעורין", "וכוסמין", "ודלמא", "לכוס"]
def paragraph17 : List String := ["דהוה", "ליה", "למימר", "פת", "חטין", "ושעורין", "וכוסמין", "ודלמא", "פת", "חטין", "לאכול", "שעורין", "וכוסמין", "לכוס"]
def paragraph18 : List String := ["דהוה", "ליה", "למימר", "פת", "חטין", "ושל", "שעורין", "ושל", "כוסמין"]
def context23ap8 : List String := ["אמר", "רבא", "אף", "אנן", "נמי", "תנינא", "שבועה", "שלא", "אוכל", "ואכל", "ושתה", "אינו", "חייב", "אלא", "אחת", "אי", "אמרת", "בשלמא", "שתיה", "בכלל", "אכילה", "איצטריך", "ליה", "לתנא", "לאשמועינן", "דאינו", "חייב", "אלא", "אחת", "אלא", "אי", "אמרת", "שתיה", "לאו", "בכלל", "אכילה", "שבועה", "שלא", "אוכל", "ואכל", "ועשה", "מלאכה", "מי", "איצטריך", "לאשמועינן", "דאינו", "חייב", "אלא", "אחת"]
def context23ap9 : List String := ["א\"ל", "אביי", "אלא", "מאי", "שתיה", "בכלל", "אכילה", "אימא", "סיפא", "שבועה", "שלא", "אוכל", "ושלא", "אשתה", "ואכל", "ושתה", "חייב", "שתים", "כיון", "דאמר", "שלא", "אוכל", "איתסר", "ליה", "בשתיה", "כי", "אמר", "שלא", "אשתה", "אמאי", "חייב", "אילו", "אמר", "שלא", "אשתה", "תרי", "זימני", "מי", "מיחייב", "תרתי"]
def context23ap10 : List String := ["אמר", "ליה", "התם", "דאמר", "שלא", "אשתה", "והדר", "אמר", "שלא", "אוכל", "דשתיה", "בכלל", "אכילה", "איתא", "אכילה", "בכלל", "שתיה", "ליתא"]
def context23bp1 : List String := ["ודלמא", "ע\"י", "תערובת"]
def context23bp2 : List String := ["אימא", "וכן", "של", "שעורים", "וכן", "של", "כוסמין", "פת", "פת", "למה", "לי", "שמע", "מיניה", "לחלק:"]
def words : List String := paragraph12 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18

def counts (foodFirst clarified : Bool) := if foodFirst && !clarified then 1 else 2
def bread (w b s : Bool) := [w,b,s].count true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context23ap8.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «abaye» then decide ((context23ap9.drop 0).take 2 = ["א\"ל", "אביי"]) else
  false

theorem orderOrClarification (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (context23ap10.drop 10).take 8 = ["דשתיה", "בכלל", "אכילה", "איתא", "אכילה", "בכלל", "שתיה", "ליתא"] ∧
     (words.drop 5).take 8 = ["כיון", "דאמר", "שלא", "אוכל", "והדר", "אמר", "שלא", "אשתה"] ∧
     (words.drop 18).take 3 = ["אכילה", "גרידתא", "היא"]) ∧
    (counts f true ≠ counts f false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem repeatedNoun (w b s : Bool) :
    ((context23bp1.drop 0).take 3 = ["ודלמא", "ע\"י", "תערובת"] ∧
     (context23bp2.drop 7).take 7 = ["פת", "פת", "למה", "לי", "שמע", "מיניה", "לחלק:"] ∧
     (words.drop 28).take 5 = ["ודלמא", "למיפטר", "נפשיה", "מאחרנייתא", "קאתי"] ∧
     (words.drop 39).take 2 = ["ודלמא", "לכוס"] ∧
     (words.drop 48).take 7 = ["ודלמא", "פת", "חטין", "לאכול", "שעורין", "וכוסמין", "לכוס"] ∧
     (words.drop 58).take 6 = ["פת", "חטין", "ושל", "שעורין", "ושל", "כוסמין"]) ∧
    (bread w b s ≠ (if w || b || s then 1 else 0) ↔ (w && b || w && s || b && s) = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> cases s <;> decide

end Talmud.SeparateWordingForFoodAndDrink
