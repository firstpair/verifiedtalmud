import VerifiedTalmud.Catalog
/-! 53b:7. The Hebrew contains a return formula where the aligned translation omits the paragraph. The following name identifies the chapter. The two-word chapter title exhausts the remainder after the closing formula. No further statement is attached to the name. -/
namespace Talmud.TheClosingFormulaForRabbanGamliel
open Catalog

def words : List String := ["הדרן", "עלך", "רבן", "גמליאל"]

abbrev closing123 := words.take 2

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 2).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 4 = ["הדרן", "עלך", "רבן", "גמליאל"]) ∧
    (closing123 = ["הדרן","עלך"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 2).take 2 = ["רבן", "גמליאל"]) ∧
    (words.drop 2 = ["רבן","גמליאל"] ∧ words.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheClosingFormulaForRabbanGamliel
