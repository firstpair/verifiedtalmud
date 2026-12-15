import VerifiedTalmud.Catalog
/-! 10b:5. Order each chain from reporter to source. The first associates Hezekiah’s merit with juxtaposing redemption and prayer. Keep the two proposed merits distinct without treating the underlying actions as mutually exclusive. -/
namespace Talmud.TwoReadingsOfWhatWasGood
open Catalog

def words : List String := ["מאי", "והטוב", "בעיניך", "עשיתי", "א\"ר", "יהודה", "אמר", "רב", "שסמך", "גאולה", "לתפלה", "ר'", "לוי", "אמר", "שגנז", "ספר", "רפואות"]

abbrev attributions := [([«rav-yehudah-b-yechezkel», «rav»], "redemption before prayer"), ([«rabbi-levi»], "concealing the medical book")]

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 2 = ["א\"ר", "יהודה"]) else
  if p = «rav» then decide ((words.drop 7).take 1 = ["רב"]) else
  if p = «rabbi-levi» then decide ((words.drop 11).take 2 = ["ר'", "לוי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 4).take 7 = ["א\"ר", "יהודה", "אמר", "רב", "שסמך", "גאולה", "לתפלה"]) ∧
    (attributions.head? = some ([«rav-yehudah-b-yechezkel»,«rav»], "redemption before prayer")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 11).take 6 = ["ר'", "לוי", "אמר", "שגנז", "ספר", "רפואות"]) ∧
    (attributions.getLast? = some ([«rabbi-levi»], "concealing the medical book") ∧ (attributions.map Prod.snd).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsOfWhatWasGood
