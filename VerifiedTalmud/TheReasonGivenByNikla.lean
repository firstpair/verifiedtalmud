import VerifiedTalmud.Catalog
/-! 23a:1. After the Gemara marker the abbreviated request for a reason occupies one word. The causal expression introduces the citation. The aligned explanation supplies Deuteronomy 25:3 and identifies degradation as the reason. The original answer quotes only the final keyword after the causal marker. -/
namespace Talmud.TheReasonGivenByNikla
open Catalog

def words : List String := ["גמ׳", "מ\"ט", "משום", "נקלה"]

abbrev question177 := (words.drop 1).take 1
abbrev answer177 := words.drop 2

theorem textualCase  :
    ((words.drop 0).take 4 = ["גמ׳", "מ\"ט", "משום", "נקלה"]) ∧
    (question177 = ["מ\"ט"] ∧ answer177.head? = some "משום") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["משום", "נקלה"]) ∧
    (answer177.drop 1 = ["נקלה"] ∧ words.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheReasonGivenByNikla
