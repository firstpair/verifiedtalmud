import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SharedCourtyardPayment
open Catalog
set_option autoImplicit false

def amount (p : Person) (s : Prop) (h d : Nat) := p=«rav-pappa» ∧ ((s ∧ d=h+h) ∨ (¬s ∧ d=h))

def attribution19 : List String := ["רב", "פפא", "אמר", "כולה", "רבי", "היא", "וסבר", "לה", "כר'", "טרפון", "דאמר", "קרן", "בחצר", "הניזק", "נזק", "שלם", "משלם"]

def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((attribution19.drop 4).take 1 = ["רבי"]) else
  if p = «rabbi-tarfon» then decide ((attribution19.drop 8).take 2 = ["כר'", "טרפון"]) else
  false

theorem multiple (s : Prop) (h d : Nat) (x : amount «rav-pappa» s h d) : (participant «rabi» = true ∧
     participant «rabbi-tarfon» = true) ∧
    (h≤d ∧ d≤h+h) := by
  refine ⟨by decide, ?_⟩
  unfold amount at *
  grind

theorem identify (s : Prop) (h d : Nat) (x : amount «rav-pappa» s h d) (k : 0<h) : (participant «rabi» = true ∧
     participant «rabbi-tarfon» = true) ∧
    ((s ↔ h<d) ∧ (¬s ↔ h=d)) := by
  refine ⟨by decide, ?_⟩
  unfold amount at *
  grind

end Talmud.SharedCourtyardPayment
