import VerifiedTalmud.Catalog
/-! 8b:3. The first flag marks payment in the agreed copper coins, the second that the silver ingot was given as the price rather than as security. They had no coins with them and left the ingot as a pledge; when the maidservant rose in value the sale was disputed. The flags are as above. No coins were paid and the ingot was not the price, so the sale was not concluded and the seller may retract. That a sale by either means would bind is the modeling assumption. -/
namespace Talmud.NoCoinsNoIngot
open Catalog

def words : List String := ["בני", "רב", "הונא", "בר", "אבין", "זבון", "ההיא", "אמתא", "בפריטי", "לא", "הוו", "בהדייהו", "אותיבי", "נסכא", "עליה", "לסוף", "אייקר", "אמתא", "אתו", "לקמיה", "דרבי", "אמי", "אמר", "להו", "פריטי", "אין", "כאן", "נסכא", "אין", "כאן"]

abbrev saleBinding (paidCoins ingotAsPrice : Bool) := paidCoins || ingotAsPrice

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 20).take 3 = ["דרבי", "אמי", "אמר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 9).take 6 = ["לא", "הוו", "בהדייהו", "אותיבי", "נסכא", "עליה"]) ∧
    (saleBinding true i = true ∧ saleBinding false true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (c g : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 24).take 6 = ["פריטי", "אין", "כאן", "נסכא", "אין", "כאן"]) ∧
    (saleBinding false false = false ∧ (saleBinding c g = false → c = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> decide

end Talmud.NoCoinsNoIngot
