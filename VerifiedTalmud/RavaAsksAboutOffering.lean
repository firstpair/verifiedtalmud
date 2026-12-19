import VerifiedTalmud.Catalog
/-! 107b:26. Rava. One who offers up. -/
namespace Talmud.RavaAsksAboutOffering
open Catalog

def words : List String := ["בעי", "רבא", "המעלה"]

abbrev question3521 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["בעי", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["בעי", "רבא"]) ∧
    (question3521 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 2).take 1 = ["המעלה"]) ∧
    (question3521 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaAsksAboutOffering
