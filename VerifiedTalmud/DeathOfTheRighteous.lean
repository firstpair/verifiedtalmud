import VerifiedTalmud.Catalog
/-! 105a:12. The flag says whether he dies naturally. He goes to his people. -/
namespace Talmud.DeathOfTheRighteous
open Catalog

def words : List String := ["ואף", "אותו", "רשע", "נתן", "סימן", "בעצמו", "אמר", "(במדבר", "כג,", "י)", "תמות", "נפשי", "מות", "ישרים", "אם", "תמות", "נפשי", "מות", "ישרים", "תהא", "אחריתי", "כמוהו", "ואם", "לאו", "הנני", "הולך", "לעמי"]

abbrev ownPeople2563 (naturalDeath : Bool) : Bool := !naturalDeath

theorem textualCase  :
    ((words.drop 10).take 4 = ["תמות", "נפשי", "מות", "ישרים"]) ∧
    (ownPeople2563 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 5 = ["ואם", "לאו", "הנני", "הולך", "לעמי"]) ∧
    (ownPeople2563 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeathOfTheRighteous
