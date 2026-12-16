import VerifiedTalmud.Catalog
/-! 33a:10. Rav Yehuda’s statement continues on 33b. The category of fodder excludes the concern about making a utensil in this case. The test tracks only whether the fodder exception removes this concern. Other materials require separate analysis. -/
namespace Talmud.FodderAndTheMakingOfAVessel
open Catalog

def words : List String := ["גמ׳", "אמר", "רב", "יהודה"]

abbrev concern233 (fodder trimming : Bool) := trimming && !fodder

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 4 = ["גמ׳", "אמר", "רב", "יהודה"]) ∧
    (concern233 true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 1).take 3 = ["אמר", "רב", "יהודה"]) ∧
    (concern233 f true = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FodderAndTheMakingOfAVessel
