import VerifiedTalmud.Catalog
/-! 22a:11. Not ridden. His awe must be upon you. -/
namespace Talmud.AweOfTheKing
open Catalog

def words : List String := ["מתני׳", "אין", "רוכבין", "על", "סוסו", "ואין", "יושבין", "על", "כסאו", "ואין", "משתמשין", "בשרביטו", "ואין", "רואין", "אותו", "כשהוא", "מסתפר", "ולא", "כשהוא", "ערום", "ולא", "כשהוא", "בבית", "המרחץ", "שנאמר", "(דברים", "יז,", "טו)", "שום", "תשים", "עליך", "מלך", "שתהא", "אימתו", "עליך:"]

abbrev ride3659 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 9 = ["מתני׳", "אין", "רוכבין", "על", "סוסו", "ואין", "יושבין", "על", "כסאו"]) ∧
    (ride3659 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 7 = ["שום", "תשים", "עליך", "מלך", "שתהא", "אימתו", "עליך:"]) ∧
    (ride3659 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AweOfTheKing
