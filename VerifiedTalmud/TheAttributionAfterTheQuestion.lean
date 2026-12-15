import VerifiedTalmud.Catalog
/-! 7b:28. The first sage transmits the saying in the name of the second. Identify their positions in this fragment. Test the end of the quotation. The substance of the saying comes later. -/
namespace Talmud.TheAttributionAfterTheQuestion
open Catalog

def words : List String := ["א\"ל", "מאי", "כולי", "האי", "א\"ל", "דאמר", "ר'", "יוחנן", "משום", "ר\"ש", "בן", "יוחי"]

abbrev chain := [(words.drop 6).take 2,(words.drop 9).take 3]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["ר'", "יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 3 = ["ר\"ש", "בן", "יוחי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 7 = ["דאמר", "ר'", "יוחנן", "משום", "ר\"ש", "בן", "יוחי"]) ∧
    (chain = [["ר'","יוחנן"],["ר\"ש","בן","יוחי"]]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 4 = ["משום", "ר\"ש", "בן", "יוחי"]) ∧
    (words[8]! = "משום" ∧ words.drop 12 = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheAttributionAfterTheQuestion
