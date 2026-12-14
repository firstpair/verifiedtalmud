import VerifiedTalmud.Catalog
/-! 52a:2–3. The first flag marks that he recognizes the coin, the second that the return falls within the time allowed in cities or villages. Recognition obliges him even after twelve months. The first flag marks a slightly worn coin, the second that only a miserly person would refuse it. Such a coin remains valid for redeeming second tithe. -/
namespace Talmud.ReturningAWornCoin
open Catalog

def paragraph2 : List String := ["עד", "מתי", "מותר", "להחזיר", "בכרכים", "עד", "כדי", "שיראה", "לשולחני", "בכפרים", "עד", "ערבי", "שבתות", "אם", "היה", "מכירה", "אפי'", "לאחר", "שנים", "עשר", "חדש", "מקבלה", "הימנו", "ואין", "לו", "עליו", "אלא", "תרעומת"]
def paragraph3 : List String := ["ונותנה", "למעשר", "שני", "ואינו", "חושש", "שאינו", "אלא", "נפש", "רעה:"]

def words : List String := paragraph2 ++ paragraph3
abbrev mustAccept (recognizes withinWindow : Bool) : Bool := recognizes || withinWindow
abbrev usableForTithe (worn refusedOnlyByMeanness : Bool) : Bool := !worn || refusedOnlyByMeanness

theorem textualCase (w : Bool) :
    ((words.drop 16).take 7 = ["אפי'", "לאחר", "שנים", "עשר", "חדש", "מקבלה", "הימנו"]) ∧
    (mustAccept true w = true ∧ mustAccept false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    ((words.drop 28).take 5 = ["ונותנה", "למעשר", "שני", "ואינו", "חושש"]) ∧
    (usableForTithe true true = true ∧ usableForTithe false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReturningAWornCoin
