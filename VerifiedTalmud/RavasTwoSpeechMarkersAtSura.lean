import VerifiedTalmud.Catalog
/-! 31b:15. The opening pair is the reporting verb and Rava’s name. The remark concerns close reading of verses. The same attribution introduces the final word even. Leave the continuation to the next page. -/
namespace Talmud.RavasTwoSpeechMarkersAtSura
open Catalog

def words : List String := ["אמר", "רבא", "עדי", "סוראה", "הוא", "דדייקי", "קראי", "מאי", "כי", "הוא", "בין", "אחים", "יפריא", "אמר", "רבא", "אפילו"]

abbrev marker := ["אמר","רבא"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["אמר", "רבא", "עדי", "סוראה", "הוא", "דדייקי", "קראי"]) ∧
    (words.take 2 = marker ∧ (words.drop 2).take 2 = ["עדי","סוראה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 12).take 4 = ["יפריא", "אמר", "רבא", "אפילו"]) ∧
    (words.reverse.take 3 = "אפילו" :: marker.reverse ∧ words.length > 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavasTwoSpeechMarkersAtSura
