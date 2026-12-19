import VerifiedTalmud.Catalog
/-! 37a:10–11. Witnesses intimidated. His blood and descendants. -/
namespace Talmud.IntimidatingCapitalWitnesses
open Catalog

def paragraph10 : List String := ["מתני׳", "כיצד", "מאיימין", "את", "העדים", "על", "עידי", "נפשות", "היו", "מכניסין", "אותן", "ומאיימין", "עליהן", "שמא", "תאמרו", "מאומד", "ומשמועה", "עד", "מפי", "עד", "ומפי", "אדם", "נאמן", "שמא", "אי", "אתם", "יודעין", "שסופנו", "לבדוק", "אתכם", "בדרישה", "ובחקירה"]
def paragraph11 : List String := ["הוו", "יודעין", "שלא", "כדיני", "ממונות", "דיני", "נפשות", "דיני", "ממונות", "אדם", "נותן", "ממון", "ומתכפר", "לו", "דיני", "נפשות", "דמו", "ודם", "זרעותיו", "תלויין", "בו", "עד", "סוף", "העולם"]

def words : List String := paragraph10 ++ paragraph11
abbrev capital3961 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 7 = ["כיצד", "מאיימין", "את", "העדים", "על", "עידי", "נפשות"]) ∧
    (capital3961 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 46).take 10 = ["דיני", "נפשות", "דמו", "ודם", "זרעותיו", "תלויין", "בו", "עד", "סוף", "העולם"]) ∧
    (capital3961 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IntimidatingCapitalWitnesses
