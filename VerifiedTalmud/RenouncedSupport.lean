import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RenouncedSupport
open Catalog
set_option autoImplicit false

def package (p : Person) (w : Prop) (s e z : Nat) := p=«rav» ∧ ((w ∧ z=e) ∨ (¬w ∧ z=s))

def attribution4 : List String := ["גמ׳", "אמר", "רב", "הונא", "אמר", "רב", "יכולה", "אשה", "לומר", "לבעלה", "איני", "ניזונת", "ואיני", "עושה", "קסבר", "כי", "תקינו", "רבנן", "מזוני", "עיקר", "ומעשה", "ידיה", "משום", "איבה", "וכי", "אמרה", "איני", "ניזונת", "ואיני", "עושה", "הרשות", "בידה"]

def participant (p : Person) : Bool :=
  if p = «rav-huna» then decide ((attribution4.drop 2).take 2 = ["רב", "הונא"]) else
  false

theorem prefer (s e x y : Nat) (a : package «rav» True s e x) (b : package «rav» False s e y) : (participant «rav-huna» = true) ∧
    ((y<x ↔ s<e) ∧ x-y=e-s) := by
  refine ⟨by decide, ?_⟩
  unfold package at *
  grind

theorem neutral (w : Prop) (s e z : Nat) (a : package «rav» w s e z) : (participant «rav-huna» = true) ∧
    (package «rav» (¬w) s e z ↔ e=s) := by
  refine ⟨by decide, ?_⟩
  unfold package at *
  grind

end Talmud.RenouncedSupport
