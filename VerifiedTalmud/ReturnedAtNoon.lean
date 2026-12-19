import VerifiedTalmud.Catalog
/-! 57a:3–8. The flag says whether at noon. Not liable. -/
namespace Talmud.ReturnedAtNoon
open Catalog

def paragraph3 : List String := ["לא", "ממקום", "שהחזירה"]
def paragraph4 : List String := ["והא", "קתני", "אינו", "חייב", "ליטפל", "בה"]
def paragraph5 : List String := ["א\"ל", "הכא", "במאי", "עסקינן", "כגון", "שהחזירה", "בצהרים"]
def paragraph6 : List String := ["ותרתי", "קתני", "והכי", "קתני", "החזירה", "שחרית", "למקום", "שיראנה", "ושכיח", "דעייל", "ונפיק", "וחזי", "לה", "אינו", "חייב", "ליטפל", "בה", "החזירה", "בצהרים", "למקום", "שיראנה", "דלא", "שכיח", "דעייל", "ונפיק", "דלא", "חזי", "לה", "ונגנבה", "או", "אבדה", "חייב", "באחריותה"]
def paragraph7 : List String := ["איתיביה", "לעולם", "הוא", "חייב", "עד", "שיחזירנה", "לרשותו", "מאי", "לעולם", "לאו", "אפילו", "מביתו", "ש\"מ", "כשומר", "שכר", "דמי"]
def paragraph8 : List String := ["א\"ל", "מודינא", "לך", "בבעלי", "חיים", "דכיון", "דנקטי", "להו", "ניגרא", "ברייתא", "בעי", "נטירותא", "יתירתא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev liable4989 (noon : Bool) : Bool := noon

theorem textualCase  :
    ((words.drop 13).take 3 = ["כגון", "שהחזירה", "בצהרים"]) ∧
    (liable4989 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 9 = ["ושכיח", "דעייל", "ונפיק", "וחזי", "לה", "אינו", "חייב", "ליטפל", "בה"]) ∧
    (liable4989 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReturnedAtNoon
