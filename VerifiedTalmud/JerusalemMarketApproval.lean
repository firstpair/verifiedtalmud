import VerifiedTalmud.Catalog
/-! 67b:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.JerusalemMarketApproval
open Catalog

def words : List String := ["משקרב", "העומר", "יוצאין", "ומוצאין", "שוק", "ירושלים", "שהוא", "מלא", "קמח", "קלי", "שלא", "ברצון", "חכמים", "דברי", "רבי", "מאיר", "ר'", "יהודה", "אומר", "ברצון", "חכמים", "היו", "עושין:"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-meir» then atWords ["רבי", "מאיר"] else
  if p = «rabbi-yehudah-b-ilai» then atWords ["ר'", "יהודה"] else
  []

theorem premise :
    witness «rabbi-meir» = [14] ∧
    witness «rabbi-yehudah-b-ilai» = [16] ∧
    atWords ["משקרב", "העומר"] = [0] ∧
    atWords ["שוק", "ירושלים", "שהוא", "מלא", "קמח", "קלי"] = [4] := by decide

theorem analysis :
    witness «rabbi-meir» = [14] ∧
    witness «rabbi-yehudah-b-ilai» = [16] ∧
    atWords ["שלא", "ברצון", "חכמים"] = [10] ∧
    atWords ["ברצון", "חכמים", "היו", "עושין:"] = [19] := by decide

end Talmud.JerusalemMarketApproval
