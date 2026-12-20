import VerifiedTalmud.Catalog
/-! 6a:1, 6a:2–3, 6a:5–6, 6a:7–9, 6a:10–11, 6a:12. Driving an animal as preparation changes the class of prohibition, while the instruction to observe Shabbat still stands. Distinguish severity from failure to override. Use the additional instruction concerning impurity as a case outside Shabbat. A rule explaining failure only by Shabbat leaves that case unexplained. For the objection use a comparison requiring the same relationship to the duty. A preparatory example does not meet it for a direct act. Under the reply, driving supplies for construction is preparatory just as in service to a parent. Compare that reading with actual building. Treat both preparatory cases as invoking one rule. Once supplied by the first case, repeating that rule adds no inference. Carry the distinction between the institution and its commander across both clauses. In this reading the common referent is the commander. -/
namespace Talmud.PreparationAndTempleReverence
open Catalog

def paragraph1 : List String := ["לאו", "דמחמר", "ואפי'", "הכי", "לא", "דחי"]
def paragraph2 : List String := ["אלא", "דקיימא", "לן", "דאתי", "עשה", "ודחי", "לא", "תעשה", "ליגמר", "מהכא", "דלא", "לידחי"]
def paragraph3 : List String := ["וכ\"ת", "שאני", "לאוי", "דשבת", "דחמירי", "והא", "תנא", "בעלמא", "קאי", "ולא", "קפריך"]
def paragraph5 : List String := ["אלא", "משום", "דאיכא", "למיפרך"]
def paragraph6 : List String := ["מה", "להנך", "שכן", "הכשר", "מצוה"]
def paragraph7 : List String := ["אלא", "סד\"א", "תיתי", "מבנין", "בית", "המקדש", "דתניא", "יכול", "יהא", "בנין", "בית", "המקדש", "דוחה", "שבת", "ת\"ל", "(ויקרא", "יט,", "ל)", "את", "שבתותי", "תשמורו", "ומקדשי", "תיראו", "כולכם", "חייבין", "בכבודי"]
def paragraph8 : List String := ["מאי", "לאו", "בבונה", "וסותר", "וטעמא", "דכתב", "רחמנא", "את", "שבתותי", "תשמורו", "הא", "לאו", "הכי", "דחי"]
def paragraph9 : List String := ["לא", "לאו", "דמחמר", "ואפילו", "הכי", "לא", "דחי", "ואלא", "דקיימא", "לן", "דאתי", "עשה", "ודחי", "ל\"ת", "ליגמר", "מהכא", "דלא", "דחי"]
def paragraph10 : List String := ["וכ\"ת", "שאני", "לאוי", "דשבת", "דחמירי", "והא", "תנא", "בעלמא", "קאי", "ולא", "קא", "פריך", "דתניא", "יכול", "אמר", "לו", "אביו", "היטמא", "או", "שאמר", "לו", "אל", "תחזיר", "יכול", "ישמע", "לו", "תלמוד", "לומר", "איש", "אמו", "ואביו", "תיראו", "וגו'", "כולכם", "חייבים", "בכבודי"]
def paragraph11 : List String := ["אלא", "משום", "דאיכא", "למיפרך", "מה", "להנך", "שכן", "הכשר", "מצוה", "הכשר", "מצוה", "תיפוק", "לי", "מהתם"]
def paragraph12 : List String := ["אין", "הכי", "נמי", "ואת", "שבתותי", "תשמורו", "ומקדשי", "תיראו", "למה", "לי", "מיבעי", "ליה", "לכדתניא", "יכול", "יתיירא", "אדם", "ממקדש", "תלמוד", "לומר", "את", "שבתותי", "תשמורו", "ואת", "מקדשי", "תיראו", "נאמרה", "שמירה", "בשבת", "ונאמרה", "מורא", "במקדש", "מה", "שמירה", "האמורה", "בשבת"]
def context5bp14 : List String := ["מאי", "לאו", "דאמר", "ליה", "שחוט", "לי", "בשל", "לי", "וטעמא", "דכתב", "רחמנא", "את", "שבתותי", "תשמורו", "הא", "לאו", "הכי", "דחי", "לא"]
def context6ap4 : List String := ["דתניא", "יכול", "אמר", "לו", "אביו", "היטמא", "או", "שאמר", "לו", "אל", "תחזיר", "יכול", "ישמע", "לו", "ת\"ל", "(ויקרא", "יט,", "ג)", "איש", "אמו", "ואביו", "תיראו", "ואת", "שבתותי", "תשמורו", "כולכם", "חייבין", "בכבודי"]
def context6bp1 : List String := ["לא", "משבת", "אתה", "מתיירא", "אלא", "ממי", "שהזהיר", "על", "השבת", "אף", "מורא", "האמורה", "במקדש", "לא", "ממקדש", "אתה", "מתיירא", "אלא", "ממי", "שהזהיר", "על", "המקדש"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12

def candidate (fulfillment ordinary : Bool) := fulfillment && ordinary
def mayInfer (exampleDirect targetDirect : Bool) := exampleDirect == targetDirect
inductive Subject where
  | sabbath | sanctuary | commander
  deriving DecidableEq
def target (x : Subject) (literal : Bool) := if literal then x else Subject.commander

theorem driving (ordinary : Bool) :
    ((context5bp14.drop 4).take 4 = ["שחוט", "לי", "בשל", "לי"] ∧
     (words.drop 0).take 6 = ["לאו", "דמחמר", "ואפי'", "הכי", "לא", "דחי"]) ∧
    (candidate false ordinary = false ∧ candidate true ordinary = ordinary) := by
  refine ⟨by decide, ?_⟩
  cases ordinary <;> decide

theorem generalRule (sabbath request : Bool) :
    ((context6ap4.drop 2).take 4 = ["אמר", "לו", "אביו", "היטמא"] ∧
     (words.drop 14).take 4 = ["ליגמר", "מהכא", "דלא", "לידחי"] ∧
     (words.drop 19).take 4 = ["שאני", "לאוי", "דשבת", "דחמירי"]) ∧
    ((sabbath && request) ≠ request ↔ request = true ∧ sabbath = false) := by
  refine ⟨by decide, ?_⟩
  cases sabbath <;> cases request <;> decide

theorem directAct (target : Bool) :
    ((words.drop 29).take 4 = ["אלא", "משום", "דאיכא", "למיפרך"] ∧
     (words.drop 35).take 3 = ["שכן", "הכשר", "מצוה"]) ∧
    (mayInfer false target = false ↔ target = true) := by
  refine ⟨by decide, ?_⟩
  cases target <;> decide

theorem construction (direct : Bool) :
    ((words.drop 45).take 7 = ["יכול", "יהא", "בנין", "בית", "המקדש", "דוחה", "שבת"] ∧
     (words.drop 66).take 2 = ["בבונה", "וסותר"] ∧
     (words.drop 78).take 3 = ["לא", "לאו", "דמחמר"]) ∧
    (mayInfer false direct ≠ mayInfer true direct) := by
  refine ⟨by decide, ?_⟩
  cases direct <;> decide

theorem independentUse (known : Bool) :
    ((context6ap4.drop 2).take 4 = ["אמר", "לו", "אביו", "היטמא"] ∧
     (words.drop 110).take 4 = ["אמר", "לו", "אביו", "היטמא"] ∧
     (words.drop 141).take 5 = ["הכשר", "מצוה", "תיפוק", "לי", "מהתם"]) ∧
    ((known || known) = known) := by
  refine ⟨by decide, ?_⟩
  cases known <;> decide

theorem objectOfReverence (a b : Bool) :
    ((context6bp1.drop 17).take 5 = ["אלא", "ממי", "שהזהיר", "על", "המקדש"] ∧
     (words.drop 171).take 6 = ["נאמרה", "שמירה", "בשבת", "ונאמרה", "מורא", "במקדש"]) ∧
    (target .sabbath a = target .sanctuary b ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PreparationAndTempleReverence
