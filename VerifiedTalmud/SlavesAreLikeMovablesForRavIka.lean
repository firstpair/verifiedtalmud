import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12a:11. The first flag says the movables are on the slaves, the second that slaves count as movables. Rav Ika says all agree slaves are like movables, so the first baraita (“he did not acquire”) holds. The Hebrew reads Rav Ika son of Rav Idi; the English says son of Rav Ami. Since slaves are like movables, the second baraita (“he acquired”) speaks of movables that are on the slaves. -/
namespace Talmud.SlavesAreLikeMovablesForRavIka
open Catalog

def words : List String := ["איכא", "דאמרי", "אמר", "רב", "איקא", "בריה", "דרב", "אידי", "דכ\"ע", "עבדי", "כמטלטלין", "דמי", "והדתניא", "לא", "קנה", "שפיר", "הא", "דתניא", "קנה", "בעודן", "עליו"]

abbrev acquiresGoods (goodsOnSlaves slavesLikeMovables : Bool) : Bool := goodsOnSlaves || !slavesLikeMovables

def inPassage (p : Person) : Bool :=
  if p = «rav-ika-son-of-rav-idi» then decide ((words.drop 3).take 5 = ["רב", "איקא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ika-son-of-rav-idi» = true ∧
     (words.drop 8).take 4 = ["דכ\"ע", "עבדי", "כמטלטלין", "דמי"]) ∧
    (acquiresGoods false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav-ika-son-of-rav-idi» = true ∧
     (words.drop 16).take 5 = ["הא", "דתניא", "קנה", "בעודן", "עליו"]) ∧
    (acquiresGoods a true = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SlavesAreLikeMovablesForRavIka
