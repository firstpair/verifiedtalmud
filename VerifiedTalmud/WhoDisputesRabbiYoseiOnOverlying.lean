import VerifiedTalmud.Catalog
/-! 126a:13. The flag says the dispute concerns overlying. The Gemara answers that it is Rabbi Shimon, as a baraita states; plain Rabbi Shimon in a baraita is taken to be Rabbi Shimon ben Yoḥai. The baraita is cited only for overlying; on another matter he is not counted as disputing in this passage. -/
namespace Talmud.WhoDisputesRabbiYoseiOnOverlying
open Catalog

def words : List String := ["ומאן", "תנא", "דפליג", "עליה", "רבי", "שמעון", "הוא", "דתניא", "ר\"ש", "אומר"]

abbrev disputes (p : Person) (onOverlying : Bool) : Bool := decide (p = «shimon-bar-yochai») && onOverlying

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 3 = ["רבי", "שמעון", "הוא"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["ומאן", "תנא", "דפליג", "עליה"]) ∧
    (disputes «shimon-bar-yochai» true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 4 = ["רבי", "שמעון", "הוא", "דתניא"]) ∧
    (disputes «shimon-bar-yochai» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoDisputesRabbiYoseiOnOverlying
