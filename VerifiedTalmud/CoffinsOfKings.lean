import VerifiedTalmud.Catalog
/-! 19b:8. The flag says whether they are kings’ coffins. No decree, for their honor. -/
namespace Talmud.CoffinsOfKings
open Catalog

def words : List String := ["ורוב", "ארונות", "יש", "בהן", "חלל", "טפח", "וגזרו", "על", "שיש", "בהן", "משום", "שאין", "בהן", "ומשום", "כבוד", "מלכים", "לא", "גזרו", "בהו", "רבנן"]

abbrev decreed2891 (kings : Bool) : Bool := !kings

theorem textualCase  :
    ((words.drop 6).take 7 = ["וגזרו", "על", "שיש", "בהן", "משום", "שאין", "בהן"]) ∧
    (decreed2891 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["ומשום", "כבוד", "מלכים", "לא", "גזרו", "בהו", "רבנן"]) ∧
    (decreed2891 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoffinsOfKings
