import VerifiedTalmud.Catalog
/-! 12a:8. The flags say whether it is an offspring and whether Rabbi Yehuda’s view is followed. It does. -/
namespace Talmud.OffspringSubstitutionDispute
open Catalog

def words : List String := ["ואין", "תמורה", "עושה", "תמורה", "ולא", "הולד", "עושה", "תמורה", "ר'", "יהודה", "אומר", "הולד", "עושה", "תמורה", "אמרו", "לו", "הקדש", "עושה", "תמורה", "ואין", "הולד", "עושה", "תמורה"]

abbrev substitutes2291 (offspring rYehuda : Bool) := !offspring || rYehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 4 = ["ולא", "הולד", "עושה", "תמורה"]) ∧
    (substitutes2291 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 3 = ["הולד", "עושה", "תמורה"]) ∧
    (substitutes2291 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OffspringSubstitutionDispute
