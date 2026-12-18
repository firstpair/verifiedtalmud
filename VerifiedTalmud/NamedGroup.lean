import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NamedGroup
open Catalog
set_option autoImplicit false

def reading (p : Person) (full : Prop) (n t : Nat) := p=«rav-pappa» ∧ (full ↔ n=t)

def attribution3 : List String := ["איבעיא", "להו", "מנה", "אותן", "מהו", "רב", "הונא", "אמר", "מנה", "אינו", "ככולכם", "ר'", "יוחנן", "משום", "ר'", "אלעזר", "דמן", "רומה", "אמר", "מנה", "הרי", "הוא", "ככולכם"]

def participant (p : Person) : Bool :=
  if p = «rav-huna» then decide ((attribution3.drop 5).take 2 = ["רב", "הונא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution3.drop 12).take 1 = ["יוחנן"]) else
  if p = «rabbi-elazar-of-rome» then decide ((attribution3.drop 15).take 3 = ["אלעזר", "דמן", "רומה"]) else
  false

theorem swap (n t : Nat) (h : n<t) : (participant «rav-huna» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-elazar-of-rome» = true) ∧
    (reading «rav-pappa» False n t ∧ ¬reading «rav-pappa» True n t ∧ reading «rav-pappa» True t t) := by
  refine ⟨by decide, ?_⟩
  unfold reading at *
  grind

theorem unknown (x y : Prop) (n t : Nat) (a : reading «rav-pappa» x n t) (b : reading «rav-pappa» (¬y) n t) : (participant «rav-huna» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-elazar-of-rome» = true) ∧
    ((x ↔ ¬y) ∧ ¬(x ↔ y)) := by
  refine ⟨by decide, ?_⟩
  unfold reading at *
  grind

end Talmud.NamedGroup
