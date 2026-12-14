import VerifiedTalmud.Catalog
/-! 30a:7–9. Take a maneh as one hundred and the second price as two hundred in the same coin. The redeemer reckons with the first buyer. The same figures are exchanged. The redeemer reckons with the last buyer, again the lower price. -/
namespace Talmud.ReckoningWithTheLowerSale
open Catalog

def paragraph7 : List String := ["מתני׳", "מכרה", "לראשון", "במנה", "ומכר", "ראשון", "לשני", "במאתים", "אינו", "מחשב", "אלא", "עם", "הראשון", "שנאמר", "{ויקרא", "כה", "}", "[לאיש]", "אשר", "מכר", "לו"]
def paragraph8 : List String := ["מכרה", "לראשון", "במאתים", "ומכר", "הראשון", "לשני", "במנה", "אינו", "מחשב", "אלא", "עם", "האחרון", "שנאמר", "(ויקרא", "כה,", "כז)", "וחשב", "את", "שני", "ממכרו", "והשיב", "את", "העודף", "לאיש", "(אשר", "מכר", "לו)", "לאיש", "אשר", "בתוכו"]
def paragraph9 : List String := ["לא", "ימכור", "ברחוק", "ויגאל", "בקרוב", "ברעה", "ויגאל", "ביפה", "ולא", "ילוה", "ויגאל", "ולא", "יגאל", "לחצאין", "ובהקדש", "מותר", "בכולן", "זה", "חומר", "בהדיוט", "מבהקדש:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9


theorem textualCase (a b : Nat) :
    ((words.drop 1).take 7 = ["מכרה", "לראשון", "במנה", "ומכר", "ראשון", "לשני", "במאתים"]) ∧
    (a = 100 → b = 200 → a ≤ b ∧ b - a = 100) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    ((words.drop 21).take 7 = ["מכרה", "לראשון", "במאתים", "ומכר", "הראשון", "לשני", "במנה"]) ∧
    (a = 200 → b = 100 → b ≤ a ∧ a - b = 100) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ReckoningWithTheLowerSale
