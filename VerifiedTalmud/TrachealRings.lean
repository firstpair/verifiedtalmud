import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TrachealRings
open Catalog
set_option autoImplicit false

def remnant (p : Person) (a b t : Nat) := (p=«rav» ∧ t≤a ∧ t≤b) ∨ (p=«rabbi-yochanan-b-napacha» ∧ a>0 ∧ b>0)

def attribution8 : List String := ["נפחתה", "כדלת", "אמר", "רב", "נחמן", "כדי", "שיכנס", "איסר", "לרחבו", "נסדקה", "אמר", "רב", "אפילו", "לא", "נשתייר", "בה", "אלא", "חוליא", "אחת", "למעלה", "וחוליא", "אחת", "למטה", "כשרה"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution8.drop 3).take 2 = ["רב", "נחמן"]) else
  false

theorem implies (a b t : Nat) (k : 0<t) (h : remnant «rav» a b t) : (participant «rav-nachman-b-yaakov» = true) ∧
    (remnant «rabbi-yochanan-b-napacha» a b t ∧ t+t≤a+b) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold remnant at *
  grind

theorem difference (a b t : Nat) : (participant «rav-nachman-b-yaakov» = true) ∧
    ((remnant «rabbi-yochanan-b-napacha» a b t ∧ ¬remnant «rav» a b t) ↔ 0<a ∧ 0<b ∧ (a<t ∨ b<t)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold remnant at *
  grind

end Talmud.TrachealRings
