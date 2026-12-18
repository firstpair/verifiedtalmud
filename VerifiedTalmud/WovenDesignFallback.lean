import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WovenDesignFallback
open Catalog
set_option autoImplicit false

def route (p : Person) (r j u b : Prop) := p=«rabbi-yirmeyah» ∧ ((u ↔ r) ∧ (b ↔ ¬r ∧ j))

def attribution7 : List String := ["א\"ל", "ליבטל", "שק", "ברובא", "אמר", "רב", "פפא", "בציפורתא", "ציפורתא", "לישלופינהו"]

def participant (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((attribution7.drop 4).take 4 = ["אמר", "רב", "פפא", "בציפורתא"]) else
  false

theorem resolution (r j u b : Prop) (h : route «rabbi-yirmeyah» r j u b) : (participant «rav-pappa» = true) ∧
    (((u ∨ b) ↔ r ∨ j) ∧ ¬(u ∧ b)) := by
  refine ⟨by decide, ?_⟩
  unfold route at *
  grind

theorem need (r j u v b w : Prop) (h : route «rabbi-yirmeyah» r j u b) (k : route «rabbi-yirmeyah» r False v w) : (participant «rav-pappa» = true) ∧
    (((u ∨ b) ∧ ¬(v ∨ w) ↔ ¬r ∧ j)) := by
  refine ⟨by decide, ?_⟩
  unfold route at *
  grind

end Talmud.WovenDesignFallback
