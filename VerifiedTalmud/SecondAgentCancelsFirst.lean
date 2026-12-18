import VerifiedTalmud.Catalog
/-! 32a:6. The flag says whether the canceller is a second agent. The second may cancel the first. -/
namespace Talmud.SecondAgentCancelsFirst
open Catalog

def words : List String := ["או", "ששלח", "אחריו", "שליח", "ל\"ל", "מהו", "דתימא", "לא", "אלימא", "שליחותיה", "דבתרא", "משליחותיה", "דקמא", "דלבטליה", "קמ\"ל"]

abbrev cancels2897 (secondAgent : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["או", "ששלח", "אחריו", "שליח", "ל\"ל"]) ∧
    (cancels2897 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 8 = ["לא", "אלימא", "שליחותיה", "דבתרא", "משליחותיה", "דקמא", "דלבטליה", "קמ\"ל"]) ∧
    (cancels2897 true = cancels2897 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondAgentCancelsFirst
