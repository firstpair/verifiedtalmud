import VerifiedTalmud.Catalog
/-! 31a:7. The flag says whether his own. He may examine. -/
namespace Talmud.ExamineAllButOwnFirstborn
open Catalog

def words : List String := ["תנו", "רבנן", "כל", "הבכורות", "אדם", "רואה", "חוץ", "משל", "עצמו", "ורואה", "את", "קדשיו", "ואת", "מעשרותיו", "ונשאל", "על", "טהרותיו"]

abbrev examine3738 (own : Bool) : Bool := !own

theorem textualCase  :
    ((words.drop 2).take 7 = ["כל", "הבכורות", "אדם", "רואה", "חוץ", "משל", "עצמו"]) ∧
    (examine3738 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["ורואה", "את", "קדשיו", "ואת", "מעשרותיו"]) ∧
    (examine3738 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExamineAllButOwnFirstborn
