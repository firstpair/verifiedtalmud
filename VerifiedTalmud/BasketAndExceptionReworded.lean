import VerifiedTalmud.Catalog
/-! 27a:2. Confine the basket to the three varieties mentioned. Listing black and white figs gives the same intended restriction as naming the whole basket with one exception. In the proposed reading of Rabbi Akiva, retaining the collective wording still permits full release. Compare it to enforcing the exception alone. Only the two ordinary varieties change. -/
namespace Talmud.BasketAndExceptionReworded
open Catalog

def words : List String := ["לא", "באומר", "אילו", "הייתי", "יודע", "שבנות", "שוח", "בתוכה", "הייתי", "אומר", "כל", "הכלכלה", "אסורה", "ובנות", "שוח", "מותרות"]

def context27ap1 : List String := ["והיו", "בה", "בנות", "שוח", "ואמר", "אילו", "הייתי", "יודע", "שבנות", "שוח", "בתוכה", "לא", "הייתי", "נודר", "הכלכלה", "אסורה", "בנות", "שוח", "מותרות", "עד", "שבא", "רבי", "עקיבא", "ולימד", "נדר", "שהותר", "מקצתו", "הותר", "כולו", "מאי", "לאו", "דאמר", "אילו", "הייתי", "יודע", "שבנות", "שוח", "בתוכה", "הייתי", "אומר", "תאנים", "שחורות", "ולבנות", "אסורות", "בנות", "שוח", "מותרות", "ורבי", "עקיבא", "היא", "ופליגי", "רבנן"]
inductive Fig where
  | black | white | shuah
  deriving DecidableEq
def enumerated (f : Fig) := f == .black || f == .white
def exceptionOnly (f : Fig) := f != .shuah
def forbidden (releaseAll : Bool) (f : Fig) := exceptionOnly f && !releaseAll
def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context27ap1.drop 21).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (f : Fig) :
    ((words.drop 2).take 6 = ["אילו", "הייתי", "יודע", "שבנות", "שוח", "בתוכה"]) ∧
    (((context27ap1.drop 40).take 7 = ["תאנים", "שחורות", "ולבנות", "אסורות", "בנות", "שוח", "מותרות"]) ∧ (enumerated f = exceptionOnly f)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Fig) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 6 = ["כל", "הכלכלה", "אסורה", "ובנות", "שוח", "מותרות"]) ∧
    (((context27ap1.drop 24).take 5 = ["נדר", "שהותר", "מקצתו", "הותר", "כולו"]) ∧ (forbidden false f ≠ forbidden true f ↔ f ≠ .shuah)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BasketAndExceptionReworded
