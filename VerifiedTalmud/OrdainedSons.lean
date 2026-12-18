import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 49a:16. Rav Idi's two ordained sons. Compare 49a:13–14 on childlessness as one of several alternatives.
MODEL: A household relation, without deciding which catalog Rav Idi is the father. No inference from ordination to wealth.
-/
namespace Talmud.OrdainedSons
open Catalog

def attribution16 : List String := ["רב", "אידי", "בר", "אבין", "נסיב", "כהנתא", "נפקו", "מיניה", "תרי", "בני", "סמיכי", "רב", "ששת", "בריה", "דרב", "אידי", "ור'", "יהושע", "בריה", "דרב", "אידי", "אמר", "ר\"פ", "אי", "לא", "נסיבנא", "כהנתא", "לא", "איעתרי"]

def participant (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((attribution16.drop 22).take 1 = ["ר\"פ"]) else
  false

theorem noSingleton (sons : Person → Prop)
    (h : sons «rav-sheshet-b-rav-idi» ∧ sons «rabbi-yehoshua-b-idi») (onlySon : Person) :
    (participant «rav-pappa» = true) ∧
    (∃ p, sons p ∧ p ≠ onlySon) := by
  refine ⟨by decide, ?_⟩
  by_cases e : onlySon = «rav-sheshet-b-rav-idi»
  · exact ⟨_,h.2,by rw [e]; decide⟩
  exact ⟨_,h.1,Ne.symm e⟩

theorem alternatives (sons : Person → Prop) (widowed divorced : Prop)
    (h : sons «rav-sheshet-b-rav-idi» ∧ sons «rabbi-yehoshua-b-idi») :
    (participant «rav-pappa» = true) ∧
    ((widowed ∨ divorced ∨ (∀ p, ¬sons p)) ↔ (widowed ∨ divorced)) := by
  refine ⟨by decide, ?_⟩
  grind

end Talmud.OrdainedSons
