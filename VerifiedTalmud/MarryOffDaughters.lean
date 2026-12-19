import VerifiedTalmud.Catalog
/-! 52b:11. Take wives. The flag says whether sons. -/
namespace Talmud.MarryOffDaughters
open Catalog

def words : List String := ["הא", "נמי", "דאורייתא", "הוא", "דכתיב", "(ירמיהו", "כט,", "ו)", "קחו", "נשים", "והולידו", "בנים", "ובנות", "וקחו", "לבניכם", "נשים", "ואת", "בנותיכם", "תנו", "לאנשים", "בשלמא", "בנים", "בידיה", "קיימי", "אלא", "בנתיה", "מי", "קיימן", "בידיה"]

abbrev inHisHands4729 (sons : Bool) : Bool := sons

theorem textualCase  :
    ((words.drop 8).take 5 = ["קחו", "נשים", "והולידו", "בנים", "ובנות"]) ∧
    (inHisHands4729 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 9 = ["בשלמא", "בנים", "בידיה", "קיימי", "אלא", "בנתיה", "מי", "קיימן", "בידיה"]) ∧
    (inHisHands4729 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MarryOffDaughters
