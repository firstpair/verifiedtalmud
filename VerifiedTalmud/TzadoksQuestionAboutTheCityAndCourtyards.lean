import VerifiedTalmud.Catalog
/-! 23a:16. Keep the numbered identity of Tzadok open. Model the two alternatives in the speech as candidates only. Test the objection against the city alternative alone. This does not establish a duty on the courtyards. -/
namespace Talmud.TzadoksQuestionAboutTheCityAndCourtyards
open Catalog

def words : List String := ["עמד", "רבי", "צדוק", "על", "מעלות", "האולם", "ואמר", "אחינו", "בית", "ישראל", "שמעו", "הרי", "הוא", "אומר", "כי", "ימצא", "חלל", "באדמה", "אנן", "על", "מי", "להביא", "על", "העיר", "או", "על", "העזרות", "וירושלים", "בת", "אתויי", "עגלה", "ערופה", "היא", "והתניא", "עשרה", "דברים", "נאמרו", "בירושלים", "וזו", "אחת", "מהן"]

inductive Site where | city | courts deriving DecidableEq
abbrev survives (cityEligible : Bool) (s : Site) := s ≠ .city ∨ cityEligible = true

theorem textualCase  :
    ((words.drop 0).take 6 = ["עמד", "רבי", "צדוק", "על", "מעלות", "האולם"] ∧
     (words.drop 18).take 9 = ["אנן", "על", "מי", "להביא", "על", "העיר", "או", "על", "העזרות"]) ∧
    (([Site.city,.courts].filter (fun s => decide (survives true s))).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Site) :
    ((words.drop 27).take 6 = ["וירושלים", "בת", "אתויי", "עגלה", "ערופה", "היא"]) ∧
    (survives false s ↔ s = .courts) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TzadoksQuestionAboutTheCityAndCourtyards
