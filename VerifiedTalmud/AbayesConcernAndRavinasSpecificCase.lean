import VerifiedTalmud.Catalog
/-! 85a:7. Abaye invokes the risk of a crack extending to an affected portion. Ravina invokes the marrow in the thigh bone. Both grounds can be represented together without treating one as the other. The model compares the two grounds in isolation. Only one is present when the risk and the specified marrow condition differ. -/
namespace Talmud.AbayesConcernAndRavinasSpecificCase
open Catalog

def words : List String := ["אביי", "אמר", "משום", "פקע", "רבינא", "אמר", "בקולית"]

abbrev grounds127 (spread marrow : Bool) := (spread,marrow)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["אביי", "אמר", "משום", "פקע"] ∧
     (words.drop 4).take 3 = ["רבינא", "אמר", "בקולית"]) ∧
    (grounds127 true true = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s m : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 3 = ["רבינא", "אמר", "בקולית"]) ∧
    (((grounds127 s m).1 ≠ (grounds127 s m).2) ↔ (s && !m || m && !s) = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

end Talmud.AbayesConcernAndRavinasSpecificCase
