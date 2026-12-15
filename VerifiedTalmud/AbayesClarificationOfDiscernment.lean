import VerifiedTalmud.Catalog
/-! 83a:14. Read the historical discussion as a test of the reported ability to distinguish tastes. The aligned commentary gives darkness as an example. Compare Abaye’s reading with allowing either taste or sight. This textual criterion is not a clinical test. -/
namespace Talmud.AbayesClarificationOfDiscernment
open Catalog

def words : List String := ["גמ׳", "ת\"ר", "מניין", "היו", "יודעין", "שהאירו", "עיניו", "משיבחין", "בין", "טוב", "לרע", "אמר", "אביי", "ובטעמא"]

abbrev speaker := «abaye»
abbrev evidence (tasteOnly taste sight : Bool) := taste || (!tasteOnly && sight)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 12).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 4 = ["משיבחין", "בין", "טוב", "לרע"] ∧
     (words.drop 11).take 3 = ["אמר", "אביי", "ובטעמא"]) ∧
    (speaker = «abaye» ∧ evidence true true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 11).take 3 = ["אמר", "אביי", "ובטעמא"]) ∧
    (evidence true t s ≠ evidence false t s ↔ t = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.AbayesClarificationOfDiscernment
