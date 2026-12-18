import VerifiedTalmud.Catalog
/-! 110a:1. An altar; the flag says whether the offerings were for Heaven. Isaiah 19:19, an altar to the Lord in Egypt. -/
namespace Talmud.AltarInAlexandria
open Catalog

def words : List String := ["ונשבעות", "לה'", "צבאות", "הלכו", "לאלכסנדריא", "של", "מצרים", "ובנו", "מזבח", "והעלו", "עליו", "לשם", "שמים", "שנאמר", "(ישעיהו", "יט,", "יט)", "ביום", "ההוא", "יהיה", "מזבח", "לה'", "בתוך", "ארץ", "מצרים"]

abbrev intent2470 (forHeaven : Bool) : String := if forHeaven then "Heaven" else "idolatry"

theorem textualCase  :
    ((words.drop 3).take 6 = ["הלכו", "לאלכסנדריא", "של", "מצרים", "ובנו", "מזבח"]) ∧
    (intent2470 true = "Heaven") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 8 = ["ביום", "ההוא", "יהיה", "מזבח", "לה'", "בתוך", "ארץ", "מצרים"]) ∧
    (intent2470 true ≠ intent2470 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AltarInAlexandria
