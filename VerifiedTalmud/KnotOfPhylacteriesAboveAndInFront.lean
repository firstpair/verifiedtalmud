import VerifiedTalmud.Catalog
/-! 35b:9. The first flag says the knot is above (on the head, not the neck), the second that it faces forward. Rav Yehuda: above, so that Israel be above and not below. Same flags. Toward the front, so that Israel be in front and not behind. -/
namespace Talmud.KnotOfPhylacteriesAboveAndInFront
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "קשר", "של", "תפילין", "צריך", "שיהא", "למעלה", "כדי", "שיהו", "ישראל", "למעלה", "ולא", "למטה", "וצריך", "שיהא", "כלפי", "פנים", "כדי", "שיהו", "ישראל", "לפנים", "ולא", "לאחור"]

abbrev knotValid (above front : Bool) : Bool := above && front

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 6 = ["קשר", "של", "תפילין", "צריך", "שיהא", "למעלה"]) ∧
    (knotValid false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 15).take 4 = ["וצריך", "שיהא", "כלפי", "פנים"]) ∧
    (knotValid a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.KnotOfPhylacteriesAboveAndInFront
