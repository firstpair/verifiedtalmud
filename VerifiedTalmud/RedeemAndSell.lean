import VerifiedTalmud.Catalog
/-! 32a:8. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.RedeemAndSell
open Catalog

def words : List String := ["אמר", "רב", "חיננא", "אמר", "רב", "וכן", "אמר", "רב", "דימי", "אמר", "רבי", "יוחנן", "נאמר", "לא", "יגאל", "במעשר", "ונאמר", "ולא", "יגאל", "בחרמים", "מה", "להלן", "מכירה", "עמו", "אף", "כאן", "מכירה", "עמו"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav» then atWords ["אמר", "רב", "וכן"] else
  if p = «rav-dimi» then atWords ["רב", "דימי"] else
  if p = «rabbi-yochanan-b-napacha» then atWords ["רבי", "יוחנן"] else
  []

theorem parallel :
    witness «rav» = [3] ∧
    witness «rav-dimi» = [7] ∧
    witness «rabbi-yochanan-b-napacha» = [10] ∧
    atWords ["לא", "יגאל", "במעשר"] = [13] ∧
    atWords ["ולא", "יגאל", "בחרמים"] = [17] := by decide

theorem sale :
    witness «rav» = [3] ∧
    witness «rabbi-yochanan-b-napacha» = [10] ∧
    atWords ["מכירה", "עמו"] = [22, 26] ∧
    atWords ["מה", "להלן"] = [20] ∧
    atWords ["אף", "כאן"] = [24] := by decide

end Talmud.RedeemAndSell
