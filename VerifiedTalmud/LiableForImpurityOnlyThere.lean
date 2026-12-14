import VerifiedTalmud.Catalog
/-! 55b:12. One is liable for impurity only in the area they go on to name (the paragraph breaks off before naming it). The first flag is impurity; the second presence within the named area. No: outside the named area there is no liability, and a pure person is never liable. -/
namespace Talmud.LiableForImpurityOnlyThere
open Catalog

def words : List String := ["א\"ר", "יהודה", "אמר", "שמואל", "אין", "חייבין", "משום", "טומאה", "אלא", "על"]

abbrev liableForImpurity (impure inNamedArea : Bool) := impure && inNamedArea

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 2 = ["א\"ר", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 6 = ["אין", "חייבין", "משום", "טומאה", "אלא", "על"]) ∧
    (liableForImpurity true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (i a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 6 = ["א\"ר", "יהודה", "אמר", "שמואל", "אין", "חייבין"]) ∧
    (liableForImpurity i false = false ∧ liableForImpurity false a = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> decide

end Talmud.LiableForImpurityOnlyThere
