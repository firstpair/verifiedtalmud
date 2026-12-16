import VerifiedTalmud.Catalog
/-! 19a:17. The preceding discussion concerns a concession for signatures on divorce documents. Here the reported application is expressly to other documents. The concluding clause names Rav Kahana as the authority imposing a sanction. The wording supplies no further identification among the numbered namesakes. -/
namespace Talmud.TheOtherDocumentsInKahanasIncident
open Catalog

def words : List String := ["דההוא", "דעבד", "עובדא", "בשאר", "שטרות", "ונגדיה", "רב", "כהנא"]

abbrev category119 := (words.drop 3).take 2

theorem textualCase  :
    ((words.drop 0).take 5 = ["דההוא", "דעבד", "עובדא", "בשאר", "שטרות"]) ∧
    (category119 = ["בשאר","שטרות"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["ונגדיה", "רב", "כהנא"]) ∧
    (words.drop 5 = ["ונגדיה","רב","כהנא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheOtherDocumentsInKahanasIncident
