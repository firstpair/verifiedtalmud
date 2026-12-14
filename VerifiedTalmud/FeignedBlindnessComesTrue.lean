import VerifiedTalmud.Catalog
/-! 68a:3. The first flag marks one who feigned the ailment, the second one who takes charity without need. The feigner does not leave the world before the ailment comes upon him. The flags are as above. He too ends by coming to need it before he dies. -/
namespace Talmud.FeignedBlindnessComesTrue
open Catalog

def words : List String := ["ת\"ר", "המסמא", "את", "עינו", "והמצבה", "את", "בטנו", "והמקפח", "את", "שוקו", "אינו", "נפטר", "מן", "העולם", "עד", "שיבא", "לידי", "כך", "המקבל", "צדקה", "ואין", "צריך", "לכך", "סופו", "אינו", "נפטר", "מן", "העולם", "עד", "שיבא", "לידי", "כך"]

abbrev comesToIt (feigned needless : Bool) := feigned || needless

theorem textualCase (n : Bool) :
    ((words.drop 1).take 17 = ["המסמא", "את", "עינו", "והמצבה", "את", "בטנו", "והמקפח", "את", "שוקו", "אינו", "נפטר", "מן", "העולם", "עד", "שיבא", "לידי", "כך"]) ∧
    (comesToIt true n = true ∧ comesToIt false false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (f : Bool) :
    ((words.drop 18).take 6 = ["המקבל", "צדקה", "ואין", "צריך", "לכך", "סופו"]) ∧
    (comesToIt f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FeignedBlindnessComesTrue
