import VerifiedTalmud.Catalog
/-! 108a:4–5. No. Says. -/
namespace Talmud.YoseHaGeliliUnresolved
open Catalog

def paragraph4 : List String := ["תיקו:"]
def paragraph5 : List String := ["ר'", "יוסי", "הגלילי", "אומר", "כו':"]

def words : List String := paragraph4 ++ paragraph5
abbrev resolved4797 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 1).take 3 = ["ר'", "יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 0).take 1 = ["תיקו:"]) ∧
    (resolved4797 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 1).take 5 = ["ר'", "יוסי", "הגלילי", "אומר", "כו':"]) ∧
    (resolved4797 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YoseHaGeliliUnresolved
