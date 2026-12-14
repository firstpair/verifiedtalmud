import VerifiedTalmud.Catalog
/-! 13a:15. The first flag marks the mother as fit for a priest, the second the view that her daughter follows her. That whoever deems the mother fit deems her daughter fit too. He is taken as the Babylonian Rav Asi. -/
namespace Talmud.RavAsiAndTheDaughter
open Catalog

def words : List String := ["הניחא", "למאן", "דאמר", "לדברי", "המכשיר", "בה", "מכשיר", "בבתה", "אלא", "למ\"ד", "לדברי", "המכשיר", "בה", "פוסל", "בבתה", "מאי", "איכא", "למימר", "רב", "אסי", "סבר", "כמ\"ד", "לדברי", "המכשיר", "בה", "מכשיר", "בבתה"]

abbrev daughterFit (motherFit sameRuleForDaughter : Bool) := motherFit && sameRuleForDaughter

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 18).take 3 = ["רב", "אסי", "סבר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-assi» = true ∧
     (words.drop 10).take 5 = ["לדברי", "המכשיר", "בה", "פוסל", "בבתה"]) ∧
    (daughterFit m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-assi» = true ∧
     (words.drop 18).take 3 = ["רב", "אסי", "סבר"]) ∧
    (daughterFit true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAsiAndTheDaughter
