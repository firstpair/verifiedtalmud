import VerifiedTalmud.Catalog
/-! 7a:10. By Torah law the husband alone brings his wife; no escort is required. The first flag marks the Sages’ decree, the second the journey. The Sages assign two Torah scholars to accompany him on the road lest he have intercourse with her on the way. -/
namespace Talmud.TwoScholarsOnTheRoadToTheTemple
open Catalog

def words : List String := ["ורבי", "יהודה", "מק\"ו", "מייתי", "לה", "והא", "רבי", "יהודה", "מקראי", "מייתי", "לה", "דתניא", "(במדבר", "ה,", "טו)", "והביא", "האיש", "את", "אשתו", "אל", "הכהן", "מן", "התורה", "האיש", "מביא", "את", "אשתו", "אבל", "אמרו", "חכמים", "מוסרין", "לו", "שני", "תלמידי", "חכמים", "שמא", "יבא", "עליה", "בדרך"]

abbrev escorts (sagesDecree onRoad : Bool) : Nat := if sagesDecree && onRoad then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 6 = ["מן", "התורה", "האיש", "מביא", "את", "אשתו"]) ∧
    (escorts false r = 0) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 30).take 5 = ["מוסרין", "לו", "שני", "תלמידי", "חכמים"]) ∧
    (escorts true true = 2 ∧ escorts true false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoScholarsOnTheRoadToTheTemple
