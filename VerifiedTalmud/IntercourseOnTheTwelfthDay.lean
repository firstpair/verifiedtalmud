import VerifiedTalmud.Catalog
/-! 72a:2–4. The first flag marks a sighting within the eleven days, the second immersion on the following day before the clean day ended. A sighting after the eleven days brings no offering. If she saw within the eleven days, immersed in the evening and then had intercourse, they are liable; if she immersed the next day, their status is suspended, so the offering is not definitely owed. -/
namespace Talmud.IntercourseOnTheTwelfthDay
open Catalog

def paragraph2 : List String := ["טבלה", "ביום", "של", "אחריו", "ושמשה", "את", "ביתה", "ואח\"כ", "ראתה", "ב\"ש", "אומרים", "מטמאין", "משכב", "ומושב", "ופטורין", "מן", "הקרבן"]
def paragraph3 : List String := ["וב\"ה", "אומרים", "ה\"ז", "גרגרן", "ומודים", "ברואה", "בתוך", "י\"א", "יום", "וטבלה", "לערב", "ושמשה", "שמטמאין", "משכב", "ומושב", "וחייבין", "בקרבן"]
def paragraph4 : List String := ["טבלה", "ביום", "של", "אחריו", "ושמשה", "ה\"ז", "תרבות", "רעה", "ומגען", "ובעילתן", "תלויין"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev offeringOwed (withinEleven immersedNextDay : Bool) := withinEleven && !immersedNextDay

theorem textualCase (n : Bool) :
    ((words.drop 14).take 3 = ["ופטורין", "מן", "הקרבן"]) ∧
    (offeringOwed false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    ((words.drop 21).take 8 = ["ומודים", "ברואה", "בתוך", "י\"א", "יום", "וטבלה", "לערב", "ושמשה"] ∧
     (words.drop 42).take 3 = ["ומגען", "ובעילתן", "תלויין"]) ∧
    (offeringOwed true false = true ∧ offeringOwed true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IntercourseOnTheTwelfthDay
