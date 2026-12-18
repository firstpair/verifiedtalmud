import VerifiedTalmud.Catalog
/-! 161b:4. Mar Zutra. The flag says whether they end on one line. No; this rule suffices. -/
namespace Talmud.WitnessesOnOneLine
open Catalog

def words : List String := ["מר", "זוטרא", "אמר", "למה", "לך", "כולי", "האי", "כל", "מקושר", "שאין", "עדיו", "כלין", "בשיטה", "אחת", "פסול"]

abbrev valid2301 (oneLine : Bool) := oneLine

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 0).take 3 = ["מר", "זוטרא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra» = true ∧
     (words.drop 7).take 8 = ["כל", "מקושר", "שאין", "עדיו", "כלין", "בשיטה", "אחת", "פסול"]) ∧
    (valid2301 false = false ∧ valid2301 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «mar-zutra» = true ∧
     (words.drop 3).take 4 = ["למה", "לך", "כולי", "האי"]) ∧
    (valid2301 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessesOnOneLine
