import VerifiedTalmud.Catalog
/-! 25a:10. The analogy compares a quality already possessed to a large vessel already at hand. Only the two stated combinations receive a value. A small vessel one lacks appears large. Physical size and perceived burden run in opposite directions in the two examples. -/
namespace Talmud.MosesAndTheRequestedVessel
open Catalog

def words : List String := ["מכלל", "דיראה", "מילתא", "זוטרתי", "היא", "אין", "לגבי", "משה", "רבינו", "מילתא", "זוטרתי", "היא", "משל", "לאדם", "שמבקשין", "הימנו", "כלי", "גדול", "ויש", "לו", "דומה", "עליו", "ככלי", "קטן", "קטן", "ואין", "לו", "דומה", "עליו", "ככלי", "גדול"]

abbrev seemsSmall (large owned : Bool) := if large == owned then some owned else none

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 7).take 2 = ["משה", "רבינו"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 6).take 6 = ["לגבי", "משה", "רבינו", "מילתא", "זוטרתי", "היא"] ∧
     (words.drop 16).take 8 = ["כלי", "גדול", "ויש", "לו", "דומה", "עליו", "ככלי", "קטן"]) ∧
    (seemsSmall true true = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «moses» = true ∧
     (words.drop 24).take 7 = ["קטן", "ואין", "לו", "דומה", "עליו", "ככלי", "גדול"]) ∧
    (seemsSmall false false = some false ∧ seemsSmall false false ≠ seemsSmall true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MosesAndTheRequestedVessel
