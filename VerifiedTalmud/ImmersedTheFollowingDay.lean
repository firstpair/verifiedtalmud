import VerifiedTalmud.Catalog
/-! 72b:9. The flag says whether she waited the whole following day before intercourse. Relying on immersion before the day ends is bad practice. -/
namespace Talmud.ImmersedTheFollowingDay
open Catalog

def words : List String := ["תנן", "טבלה", "יום", "שלאחריו", "ושמשה", "הרי", "זו", "תרבות", "רעה"]

abbrev proper2410 (waitedFullDay : Bool) : Bool := waitedFullDay

theorem textualCase  :
    ((words.drop 1).take 4 = ["טבלה", "יום", "שלאחריו", "ושמשה"]) ∧
    (proper2410 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["הרי", "זו", "תרבות", "רעה"]) ∧
    (proper2410 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImmersedTheFollowingDay
