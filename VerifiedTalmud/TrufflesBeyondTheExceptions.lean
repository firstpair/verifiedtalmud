import VerifiedTalmud.Catalog
/-! 27a:9. The mishna names two exclusions, water and salt; the input counts any further unstated exclusions. Truffles and mushrooms are also excluded though unlisted, so four in all; hence one does not learn from general rules even where “except” is said. The Gemara gives this proof in the name of Ravina, or some say Rav Naḥman; the module leaves the attribution unnamed. -/
namespace Talmud.TrufflesBeyondTheExceptions
open Catalog

def words : List String := ["אמר", "רבינא", "ואיתימא", "רב", "נחמן", "אף", "אנן", "נמי", "תנינא", "בכל", "מערבין", "ומשתתפין", "חוץ", "מן", "המים", "והמלח", "ותו", "ליכא", "והא", "איכא", "כמיהין", "ופטריות", "אלא", "שמע", "מינה", "אין", "למידין", "מן", "הכללות", "ואפי'", "במקום", "שנאמר", "בו", "חוץ:"]

abbrev excluded (stated unstated : Nat) : Nat := stated + unstated

theorem textualCase (k : Nat) :
    ((words.drop 12).take 4 = ["חוץ", "מן", "המים", "והמלח"]) ∧
    (excluded 2 k = 2 + k) := by
  refine ⟨by decide, ?_⟩
  unfold excluded
  omega

theorem consequence  :
    ((words.drop 18).take 4 = ["והא", "איכא", "כמיהין", "ופטריות"]) ∧
    (excluded 2 2 = 4 ∧ excluded 2 2 ≠ 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TrufflesBeyondTheExceptions
