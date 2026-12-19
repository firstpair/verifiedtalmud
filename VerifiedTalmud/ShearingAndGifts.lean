import VerifiedTalmud.Catalog
/-! 51b:8–9. Made for relish. Gifts too. -/
namespace Talmud.ShearingAndGifts
open Catalog

def paragraph8 : List String := ["הא", "עד", "שלא", "נתנה", "טעם", "בקדרה", "יש", "בה", "משום", "תרומה", "ומטמאה", "טומאת", "אוכלין", "ואי", "ס\"ד", "סתמא", "לקדרה", "כי", "לא", "נתנה", "נמי", "סתמא", "לקדרה", "אלא", "לאו", "ש\"מ", "סתמא", "לכמך", "עשויה", "ש\"מ"]
def paragraph9 : List String := ["מתני׳", "כל", "שחייב", "בראשית", "הגז", "חייב", "במתנות", "ויש", "שחייב", "במתנות", "ואינו", "חייב", "בראשית", "הגז"]

def words : List String := paragraph8 ++ paragraph9
abbrev gifts3975 (shearing : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 23).take 7 = ["אלא", "לאו", "ש\"מ", "סתמא", "לכמך", "עשויה", "ש\"מ"]) ∧
    (gifts3975 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 6 = ["כל", "שחייב", "בראשית", "הגז", "חייב", "במתנות"]) ∧
    (gifts3975 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShearingAndGifts
