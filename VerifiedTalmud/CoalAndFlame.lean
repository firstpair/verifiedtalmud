import VerifiedTalmud.Catalog
/-! 39a:4–6. The mishna gives three rulings (boundary, misuse, carrying); the baraita adds two more (idolatry, vows) for five. The flags mark idolatry and consecrated property; the flame is set true. People shun idolatry so the Rabbis did not decree; they decreed for consecrated property. -/
namespace Talmud.CoalAndFlame
open Catalog

def paragraph4 : List String := ["מתני׳", "הגחלת", "כרגלי", "הבעלים", "ושלהבת", "בכל", "מקום", "גחלת", "של", "הקדש", "מועלין", "בה", "ושלהבת", "לא", "נהנין", "ולא", "מועלין", "המוציא", "גחלת", "לרה\"ר", "חייב", "ושלהבת", "פטור:"]
def paragraph5 : List String := ["גמ׳", "ת\"ר", "חמשה", "דברים", "נאמרו", "בגחלת", "הגחלת", "כרגלי", "הבעלים", "ושלהבת", "בכל", "מקום", "גחלת", "של", "הקדש", "מועלין", "בה", "ושלהבת", "לא", "נהנין", "ולא", "מועלין", "גחלת", "של", "ע\"ז", "אסורה", "ושלהבת", "מותרת", "המוציא", "גחלת", "לרשות", "הרבים", "חייב", "ושלהבת", "פטור", "המודר", "הנאה", "מחבירו", "אסור", "בגחלתו", "ומותר", "בשלהבתו"]
def paragraph6 : List String := ["מאי", "שנא", "שלהבת", "ע\"ז", "דשריא", "ומאי", "שנא", "דהקדש", "דאסירא", "ע\"ז", "דמאיסה", "ובדילי", "אינשי", "מינה", "לא", "גזרו", "בה", "רבנן", "הקדש", "דלא", "מאיס", "ולא", "בדילי", "אינשי", "מיניה", "גזרו", "ביה", "רבנן:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev count (coal flame : Nat) : Nat := coal + flame
abbrev forbidden (idolatry consecrated flame : Bool) : Bool := !flame || (consecrated && !idolatry)

theorem textualCase (c : Nat) :
    ((words.drop 1).take 5 = ["הגחלת", "כרגלי", "הבעלים", "ושלהבת", "בכל"]) ∧
    (count 3 2 = 5 ∧ count c 0 = c) := by
  refine ⟨by decide, ?_⟩
  simp [count]

theorem consequence (i c : Bool) :
    ((words.drop 65).take 9 = ["מאי", "שנא", "שלהבת", "ע\"ז", "דשריא", "ומאי", "שנא", "דהקדש", "דאסירא"]) ∧
    (forbidden true false true = false ∧ forbidden false true true = true ∧ forbidden i c false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> decide

end Talmud.CoalAndFlame
