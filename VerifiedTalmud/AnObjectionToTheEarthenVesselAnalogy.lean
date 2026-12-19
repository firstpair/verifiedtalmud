import VerifiedTalmud.Catalog
/-! 15b:8. The challenge to Rabbi Yishmael invokes cedar, hyssop and crimson thread. Treat any such distinguishing demand as enough to raise an objection to an unrestricted analogy. Rabba reads the phrase as referring back to the previously described vessel. Model that as a distinct ground for requiring a new one. No transfer of all the other materials is assumed. -/
namespace Talmud.AnObjectionToTheEarthenVesselAnalogy
open Catalog

def words : List String := ["איכא", "למיפרך", "מה", "למצורע", "שכן", "טעון", "עץ", "ארז", "ואזוב", "ושני", "תולעת"]

def context15bp4 : List String := ["גמ׳", "תנא", "פילי", "של", "חרס", "חדשה", "דברי", "רבי", "ישמעאל", "מאי", "טעמא", "דרבי", "ישמעאל", "גמר", "כלי", "כלי", "ממצורע", "מה", "להלן", "חרס", "חדשה", "אף", "כאן", "חרס", "חדשה"]
def context15bp9 : List String := ["אמר", "רבה", "אמר", "קרא", "בכלי", "חרס", "כלי", "שאמרתי", "לך", "כבר"]
def distinct (cedar hyssop wool : Bool) := cedar || hyssop || wool
def support (common distinctFeatures reference : Bool) := (common && !distinctFeatures) || reference
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context15bp4.drop 7).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbah-b-nachmani» then decide ((context15bp9.drop 0).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (c h w : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 11 = ["איכא", "למיפרך", "מה", "למצורע", "שכן", "טעון", "עץ", "ארז", "ואזוב", "ושני", "תולעת"]) ∧
    (((context15bp4.drop 17).take 8 = ["מה", "להלן", "חרס", "חדשה", "אף", "כאן", "חרס", "חדשה"]) ∧ (support true (distinct c h w) false = true ↔ c = false ∧ h = false ∧ w = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> cases w <;> decide

theorem consequence (common ref : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 4 = ["איכא", "למיפרך", "מה", "למצורע"]) ∧
    (((context15bp9.drop 6).take 4 = ["כלי", "שאמרתי", "לך", "כבר"]) ∧ (support common true ref = ref ∧ support common true true ≠ support common true false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases common <;> cases ref <;> decide

end Talmud.AnObjectionToTheEarthenVesselAnalogy
