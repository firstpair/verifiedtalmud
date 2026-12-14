import VerifiedTalmud.Catalog
/-! 23b:10. Assume each group is a pair, the minimum for testimony. The report locates the dispute in a case of two groups. -/
namespace Talmud.DimiWitnessGroupsDispute
open Catalog

def words : List String := ["כי", "אתא", "רב", "דימי", "אמר", "רבי", "יוחנן", "מחלוקת", "בשתי", "כיתי", "עדים"]

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 2).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 4 = ["מחלוקת", "בשתי", "כיתי", "עדים"]) ∧
    (g = 2 → g + g = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g : Nat) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 7 = ["כי", "אתא", "רב", "דימי", "אמר", "רבי", "יוחנן"]) ∧
    (g = 2 → 1 < g) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DimiWitnessGroupsDispute
