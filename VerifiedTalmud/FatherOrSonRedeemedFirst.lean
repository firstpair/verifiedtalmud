import VerifiedTalmud.Catalog
/-! 29a:18. The flags mark Rabbi Yehuda’s view and that there is money for both; the number names who comes first (1 the father, 2 the son, 0 both alike). The model assumes, as the Gemara goes on to explain, that there is money for only one redemption; the first tanna puts the father first. Rabbi Yehuda (the Tanna Rabbi Yehuda bar Il’ai) puts the son first, since that mitzva is on his father, while the father’s own redemption was his father’s duty. -/
namespace Talmud.FatherOrSonRedeemedFirst
open Catalog

def words : List String := ["תנו", "רבנן", "הוא", "לפדות", "ובנו", "לפדות", "הוא", "קודם", "לבנו", "רבי", "יהודה", "אומר", "בנו", "קודמו", "שזה", "מצותו", "על", "אביו", "וזה", "מצות", "בנו", "עליו"]

abbrev firstRedeemed (rJudahsView enoughForBoth : Bool) : Nat := if enoughForBoth then 0 else if rJudahsView then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 3 = ["הוא", "קודם", "לבנו"]) ∧
    (firstRedeemed false false = 1 ∧ firstRedeemed r true = 0) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 5 = ["רבי", "יהודה", "אומר", "בנו", "קודמו"]) ∧
    (firstRedeemed true false = 2 ∧ firstRedeemed true false ≠ firstRedeemed false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatherOrSonRedeemedFirst
