import VerifiedTalmud.Catalog
/-! 99a:1. The flags mark the final clause and the assumption that one author wrote both clauses; true means Rabbi Meir. Since the end is Rabbi Meir’s, he assumed the beginning was too. No: the end is Rabbi Meir’s and the beginning is the Rabbis’. -/
namespace Talmud.BeginningAndEndOfTheMishna
open Catalog

def words : List String := ["הוא", "סבר", "מדסיפא", "ר\"מ", "רישא", "נמי", "ר\"מ", "ולא", "היא", "סיפא", "ר\"מ", "ורישא", "רבנן:"]

abbrev isMeir (clauseIsEnd sameAuthorAssumed : Bool) : Bool := clauseIsEnd || sameAuthorAssumed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 2 = ["מדסיפא", "ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 3 = ["הוא", "סבר", "מדסיפא"]) ∧
    (isMeir false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 3 = ["ולא", "היא", "סיפא"]) ∧
    (isMeir false false = false ∧ isMeir true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeginningAndEndOfTheMishna
