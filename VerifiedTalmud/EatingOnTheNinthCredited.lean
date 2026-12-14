import VerifiedTalmud.Catalog
/-! 9a:8. Number the days of the month. The teacher is Ḥiyya bar Rav of Difti, who has no catalog entry. A true flag marks one who eats and drinks on the ninth. -/
namespace Talmud.EatingOnTheNinthCredited
open Catalog

def words : List String := ["ור\"ע", "האי", "ועניתם", "את", "נפשותיכם", "בתשעה", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכדתני", "חייא", "בר", "רב", "מדפתי", "דתני", "חייא", "בר", "רב", "מדפתי", "ועניתם", "את", "נפשותיכם", "בתשעה", "וכי", "בתשעה", "מתענין", "והלא", "בעשירי", "מתענין", "אלא", "לומר", "לך", "כל", "האוכל", "ושותה", "בתשיעי", "מעלה", "עליו", "הכתוב"]

abbrev credited (eatsNinth : Bool) := eatsNinth

theorem textualCase (e f : Nat) :
    ((words.drop 25).take 6 = ["וכי", "בתשעה", "מתענין", "והלא", "בעשירי", "מתענין"]) ∧
    (e = 9 → f = 10 → e + 1 = f) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Bool) :
    ((words.drop 34).take 4 = ["כל", "האוכל", "ושותה", "בתשיעי"]) ∧
    (credited n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.EatingOnTheNinthCredited
