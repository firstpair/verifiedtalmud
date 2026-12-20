import VerifiedTalmud.Catalog
/-! 85a:14. In the discussion after Rabbi Elazar son of Rabbi Shimon’s case, isolate the presentation issue. Given suitability on other grounds, washing changes the result only if there is dirt. Use the rebuke about presenting such an item to a governor to motivate cleanliness. Washing cannot by itself supply an independent condition of fitness. -/
namespace Talmud.WashingBelowTheAltar
open Catalog

def words : List String := ["ואלא", "דקתני", "כיצד", "עושה", "מוריד", "את", "הקרבים", "למטה", "ומדיחן", "למה", "לי"]
def context85ap13 : List String := ["ולמאן", "דאמר", "אין", "הפשט", "ונתוח", "בראש", "המזבח", "מאי", "איכא", "למימר", "הכא", "במאי", "עסקינן", "כגון", "שהיתה", "לו", "שעת", "הכושר", "ונפסלה", "ורבי", "אלעזר", "ברבי", "שמעון", "היא", "דאמר", "כיון", "שנזרק", "הדם", "והורצה", "בשר", "שעה", "אחת", "יפשיטנה", "ועורה", "לכהנים"]
def context85ap15 : List String := ["היכי", "נעביד", "נקרבינהו", "בפרתייהו", "(מלאכי", "א,", "ח)", "הקריבהו", "נא", "לפחתך", "הירצך", "או", "הישא", "פניך"]


def presentable (fit dirty washed : Bool) := fit && (!dirty || washed)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((context85ap13.drop 20).take 3 = ["אלעזר", "ברבי", "שמעון"]) else
  false

theorem needForCleaning (f d : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (context85ap13.drop 14).take 5 = ["שהיתה", "לו", "שעת", "הכושר", "ונפסלה"] ∧
     (context85ap15.drop 2).take 2 = ["נקרבינהו", "בפרתייהו"] ∧
     (words.drop 4).take 5 = ["מוריד", "את", "הקרבים", "למטה", "ומדיחן"]) ∧
    (presentable f d true ≠ presentable f d false ↔ f = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

theorem separateQuestion (f d : Bool) :
    ((context85ap15.drop 7).take 3 = ["הקריבהו", "נא", "לפחתך"] ∧
     (words.drop 0).take 4 = ["ואלא", "דקתני", "כיצד", "עושה"] ∧
     (words.drop 9).take 2 = ["למה", "לי"]) ∧
    ((presentable f d true = false ∧ d = true) ↔ f = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

end Talmud.WashingBelowTheAltar
