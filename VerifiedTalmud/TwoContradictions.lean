import VerifiedTalmud.Catalog
/-! 22a:23. Between two statements of Rabbi Yehuda. Between two statements of the Rabbis. -/
namespace Talmud.TwoContradictions
open Catalog

def words : List String := ["ורמי", "דר'", "יהודה", "אדר'", "יהודה", "ורמי", "דרבנן", "אדרבנן"]

abbrev contradictions2513 : List String := ["Rabbi Yehuda","the Rabbis"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["דר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["ורמי", "דר'", "יהודה", "אדר'", "יהודה"]) ∧
    (contradictions2513.head? = some "Rabbi Yehuda") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 3 = ["ורמי", "דרבנן", "אדרבנן"]) ∧
    (contradictions2513.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoContradictions
