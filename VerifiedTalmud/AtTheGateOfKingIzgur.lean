import VerifiedTalmud.Catalog
/-! 61a:16. Ameimar, Mar Zutra and Rav Ashi were sitting there. King Izgur (אזגור מלכא) has no catalog entry and is not modeled. Rav Ashi saw Mar Zutra as the king’s butler passed with food; in this paragraph he sees no one else. -/
namespace Talmud.AtTheGateOfKingIzgur
open Catalog

def words : List String := ["אמימר", "ומר", "זוטרא", "ורב", "אשי", "הוו", "קא", "יתבי", "אפיתחא", "דבי", "אזגור", "מלכא", "חליף", "ואזיל", "אטורנגא", "דמלכא", "חזייה", "רב", "אשי", "למר", "זוטרא"]

abbrev sitting (p : Person) : Bool := decide (p = «amemar») || decide (p = «mar-zutra») || decide (p = «rav-ashi»)
abbrev saw (p q : Person) : Bool := decide (p = «rav-ashi») && decide (q = «mar-zutra»)

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 0).take 1 = ["אמימר"]) else
  if p = «mar-zutra» then decide ((words.drop 1).take 2 = ["ומר", "זוטרא"]) else
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["ורב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «amemar» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 8 = ["אמימר", "ומר", "זוטרא", "ורב", "אשי", "הוו", "קא", "יתבי"]) ∧
    (sitting «amemar» = true ∧ sitting «mar-zutra» = true ∧ sitting «rav-ashi» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «amemar» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 16).take 5 = ["חזייה", "רב", "אשי", "למר", "זוטרא"]) ∧
    (saw «rav-ashi» «mar-zutra» = true ∧ ∀ q : Person, saw «rav-ashi» q = true → q = «mar-zutra») := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro q h
  simp [saw] at h
  exact h

end Talmud.AtTheGateOfKingIzgur
