import VerifiedTalmud.Catalog
/-! 54b:14. Prices are in sela: pulled at 1, now worth 2. The buyer pays the one sela and gains the other. On Rabbi Meir’s view (ר״מ) money acquires consecrated property, so the buyer could not gain the sela; the mishna therefore follows Rabbi Yehuda (the Tanna, rabbi-yehudah-b-ilai), on whose view the buyer pays the earlier price. -/
namespace Talmud.TitheBoughtAtOneSelaRedeemedAtTwo
open Catalog

def words : List String := ["ת\"ש", "משך", "הימנו", "מעשר", "בסלע", "ולא", "הספיק", "לפדותו", "עד", "שעמד", "בשתים", "נותן", "סלע", "ומשתכר", "בסלע", "ומעשר", "שני", "שלו", "מני", "אילימא", "ר\"מ", "אמאי", "משתכר", "בסלע", "(ויקרא", "כז,", "כג)", "ונתן", "את", "הכסף", "וקם", "לו", "אמר", "רחמנא", "אלא", "לאו", "ר'", "יהודה"]

abbrev buyerPays (priceAtPull priceNow : Nat) (yehudaView : Bool) : Nat := if yehudaView then priceAtPull else priceNow
abbrev meirSage : Person := «rabbi-meir»
abbrev yehudaSage : Person := «rabbi-yehudah-b-ilai»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 20).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 37).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 4 = ["נותן", "סלע", "ומשתכר", "בסלע"]) ∧
    (buyerPays 1 2 true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 3 = ["אמאי", "משתכר", "בסלע"]) ∧
    (meirSage = «rabbi-meir» ∧ yehudaSage = «rabbi-yehudah-b-ilai» ∧ buyerPays 1 2 false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TitheBoughtAtOneSelaRedeemedAtTwo
