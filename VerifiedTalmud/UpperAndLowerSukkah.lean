import VerifiedTalmud.Catalog
/-! 10a:1–2. The flag says whether shade exceeds sun. More sun. -/
namespace Talmud.UpperAndLowerSukkah
open Catalog

def paragraph1 : List String := ["היכי", "דמי", "כגון", "שהתחתונה", "צלתה", "מרובה", "מחמתה", "ועליונה", "חמתה", "מרובה", "מצלתה", "וקיימי", "תרוייהו", "בתוך", "עשרים"]
def paragraph2 : List String := ["ופעמים", "שהעליונה", "כשרה", "ותחתונה", "פסולה", "ה\"ד", "כגון", "דתרוייהו", "צלתן", "מרובה", "מחמתן", "וקיימא", "עליונה", "בתוך", "עשרים"]

def words : List String := paragraph1 ++ paragraph2
abbrev valid3977 (shadeMore : Bool) : Bool := shadeMore

theorem textualCase  :
    ((words.drop 2).take 5 = ["כגון", "שהתחתונה", "צלתה", "מרובה", "מחמתה"]) ∧
    (valid3977 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["ועליונה", "חמתה", "מרובה", "מצלתה"]) ∧
    (valid3977 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UpperAndLowerSukkah
