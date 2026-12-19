import VerifiedTalmud.Catalog
/-! 58b:3–6. Frankincense. Daily coals. -/
namespace Talmud.TakenInsideGivenOutside
open Catalog

def paragraph3 : List String := ["כל", "הניטל", "בפנים", "לינתן", "בחוץ", "מאי", "ניהו", "אילימא", "שירים", "בהדיא", "כתיב", "בהו", "(ויקרא", "ד,", "ז)", "אל", "יסוד", "מזבח", "העולה", "אשר", "פתח", "אהל", "מועד"]
def paragraph4 : List String := ["ותו", "כל", "הניטל", "בחוץ", "לינתן", "בפנים", "מאי", "ניהו", "אילימא", "גחלים", "של", "יום", "הכיפורים", "בהדיא", "כתיב", "בהו", "(ויקרא", "טז,", "יב)", "ולקח", "מלא", "המחתה", "גחלי", "אש", "וגו'"]
def paragraph5 : List String := ["אלא", "כל", "הניטל", "בפנים", "לינתן", "בחוץ", "שני", "בזיכי", "לבונה", "של", "לחם", "הפנים", "דגמרי", "משירים"]
def paragraph6 : List String := ["הניטל", "בחוץ", "לינתן", "בפנים", "גחלים", "דכל", "יומא", "ויומא", "דגמרן", "מגחלים", "של", "יום", "הכפורים"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev learned5298 : Bool := true

theorem textualCase  :
    ((words.drop 54).take 8 = ["שני", "בזיכי", "לבונה", "של", "לחם", "הפנים", "דגמרי", "משירים"]) ∧
    (learned5298 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 66).take 9 = ["גחלים", "דכל", "יומא", "ויומא", "דגמרן", "מגחלים", "של", "יום", "הכפורים"]) ∧
    (learned5298 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TakenInsideGivenOutside
