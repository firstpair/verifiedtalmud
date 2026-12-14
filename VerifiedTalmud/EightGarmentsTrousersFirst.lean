import VerifiedTalmud.Catalog
/-! 49b:14–16. The ordinary priest wears four and the High Priest eight. The numbers give the position in dressing. The Mishnah follows the order of the verse, which names the tunic first because it covers the whole body. -/
namespace Talmud.EightGarmentsTrousersFirst
open Catalog

def paragraph14 : List String := ["ולאפוקי", "מהא", "דתנן", "כהן", "גדול", "משמש", "בשמונה", "כלים", "והדיוט", "בארבעה", "בכתונת", "במכנסים", "במצנפת", "ואבנט", "מוסיף", "עליהן", "כהן", "גדול", "חושן", "ואפוד", "ומעיל", "וציץ"]
def paragraph15 : List String := ["ותניא", "מנין", "שלא", "יהא", "דבר", "קודם", "למכנסים", "שנאמר", "(ויקרא", "טז,", "ד)", "ומכנסי", "בד", "יהיו", "על", "בשרו"]
def paragraph16 : List String := ["ותנא", "מאי", "טעמא", "אקדמיה", "לכתונת", "משום", "דאקדמיה", "קרא", "וקרא", "מאי", "טעמא", "אקדמיה", "משום", "דמכסיא", "כולה", "גופיה", "עדיפא", "ליה:"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev orderKept (trousers tunic : Nat) : Bool := decide (trousers < tunic)

theorem textualCase (ordinary high : Nat) :
    ((words.drop 3).take 7 = ["כהן", "גדול", "משמש", "בשמונה", "כלים", "והדיוט", "בארבעה"]) ∧
    (ordinary = 4 → high = 8 → high - ordinary = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    ((words.drop 24).take 5 = ["שלא", "יהא", "דבר", "קודם", "למכנסים"]) ∧
    (orderKept 1 2 = true ∧ orderKept 2 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EightGarmentsTrousersFirst
