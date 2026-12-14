import VerifiedTalmud.Catalog
/-! 40a:8. The first flag marks a hole in the roof of the Sanctuary, the second sprinkling inside it. With the roof breached the place no longer counts as the Tent of Meeting. The speaker is written ר"ש, so no person is linked. The first flag records that “in the Tent of Meeting” is used for the breached roof, the second that the word “asher” is expounded. The other view uses the phrase for the roof and does not expound “asher”, so it has no source for four placements. -/
namespace Talmud.TentOfMeetingAndTheBreachedRoof
open Catalog

def words : List String := ["ור\"ש", "האי", "באהל", "מועד", "מאי", "עביד", "ליה", "באהל", "מועד", "מבעי", "ליה", "שאם", "נפחתה", "תקרה", "של", "היכל", "לא", "היה", "מזה", "ואידך", "מאשר", "ואידך", "אשר", "לא", "דריש"]

abbrev maySprinkle (roofBreached inside : Bool) : Bool := inside && !roofBreached
abbrev fourCornersSource (tentForRoof expoundsAsher : Bool) : Bool := !tentForRoof || expoundsAsher

theorem textualCase (i : Bool) :
    ((words.drop 11).take 8 = ["שאם", "נפחתה", "תקרה", "של", "היכל", "לא", "היה", "מזה"]) ∧
    (maySprinkle true i = false ∧ maySprinkle false true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a : Bool) :
    ((words.drop 21).take 4 = ["ואידך", "אשר", "לא", "דריש"]) ∧
    (fourCornersSource true false = false ∧ fourCornersSource false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TentOfMeetingAndTheBreachedRoof
