import VerifiedTalmud.Catalog
/-! 118a:2. Not heeded. Not heeded. -/
namespace Talmud.WorkerTakeWhatYouMade
open Catalog

def words : List String := ["השוכר", "את", "הפועל", "לעשות", "עמו", "בתבן", "ובקש", "ואמר", "לו", "תן", "לי", "שכרי", "ואמר", "לו", "טול", "מה", "שעשית", "בשכרך", "אין", "שומעין", "לו", "משקבל", "עליו", "ואמר", "לו", "הילך", "שכרך", "ואני", "אטול", "את", "שלי", "אין", "שומעין", "לו:"]

abbrev heeded4798 : Bool := false

theorem textualCase  :
    ((words.drop 14).take 7 = ["טול", "מה", "שעשית", "בשכרך", "אין", "שומעין", "לו"]) ∧
    (heeded4798 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 9 = ["הילך", "שכרך", "ואני", "אטול", "את", "שלי", "אין", "שומעין", "לו:"]) ∧
    (heeded4798 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WorkerTakeWhatYouMade
