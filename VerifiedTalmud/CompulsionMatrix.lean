import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CompulsionMatrix
open Catalog
set_option autoImplicit false

def effect (p : Person) (j l v d : Prop) := p=«shmuel-(amora)» ∧ (v ↔ j ∧ l) ∧ (d ↔ j ∨ l)

def attribution3 : List String := ["גמ׳", "אמר", "ר\"נ", "אמר", "שמואל", "גט", "המעושה", "בישראל", "כדין", "כשר", "שלא", "כדין", "פסול", "ופוסל"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution3.drop 1).take 3 = ["אמר", "ר\"נ", "אמר"]) else
  false

theorem split (j l v d : Prop) (h : effect «shmuel-(amora)» j l v d) : (participant «rav-nachman-b-yaakov» = true) ∧
    ((d ∧ ¬v ↔ ¬(j ↔ l)) ∧ (v → d)) := by
  refine ⟨by decide, ?_⟩
  unfold effect at *
  grind

theorem locate (j l v d : Prop) (h : effect «shmuel-(amora)» j l v d) (a : v ↔ d) : (participant «rav-nachman-b-yaakov» = true) ∧
    ((j ↔ l) ∧ (j ↔ v)) := by
  refine ⟨by decide, ?_⟩
  unfold effect at *
  grind

end Talmud.CompulsionMatrix
