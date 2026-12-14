import VerifiedTalmud.Catalog
/-! 116a:10. The second dipping is done to prompt the children’s questions; Rav Safra asks how such a practice can be called an obligation. The first flag is wording of obligation; the second a practice for the children. On other nights we do not dip even once; on this night, twice. -/
namespace Talmud.DippingTwiceTonight
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "ספרא", "חיובא", "לדרדקי", "אלא", "אמר", "רב", "ספרא", "הכי", "קתני", "אין", "אנו", "מטבילין", "אפילו", "פעם", "אחת", "הלילה", "הזה", "שתי", "פעמים:"]

abbrev fitsObligation (obligationWording forChildren : Bool) := !(obligationWording && forChildren)
abbrev dips (passoverNight : Bool) : Nat := if passoverNight then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 0).take 4 = ["מתקיף", "לה", "רב", "ספרא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-safra» = true ∧
     (words.drop 0).take 6 = ["מתקיף", "לה", "רב", "ספרא", "חיובא", "לדרדקי"]) ∧
    (fitsObligation true true = false ∧ fitsObligation false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-safra» = true ∧
     (words.drop 12).take 9 = ["אין", "אנו", "מטבילין", "אפילו", "פעם", "אחת", "הלילה", "הזה", "שתי"]) ∧
    (dips true = 2 ∧ dips false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DippingTwiceTonight
