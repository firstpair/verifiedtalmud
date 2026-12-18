import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HangingInference
open Catalog
set_option autoImplicit false

def compatible (p q : Person) (a s d : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ q=«rabbi-yehoshua-b-hananyah» ∧ s ∧ (¬a ∨ d)

def attribution8 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "ממאי", "דלמא", "דכולי", "עלמא", "קדושה", "ראשונה", "קידשה", "לשעתה", "וקידשה", "לעתיד", "לבוא", "ומר", "מאי", "דשמיע", "ליה", "קאמר", "ומר", "מאי", "דשמיע", "ליה", "קאמר", "וכי", "תימא", "קלעים", "לר\"א", "למה", "לי", "לצניעותא", "בעלמא"]

def participant (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((attribution8.drop 1).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((attribution8.drop 2).take 2 = ["לרב", "אשי"]) else
  false

theorem ambiguity (d : Prop) : (participant «ravina-(i)» = true ∧
     participant «rav-ashi» = true) ∧
    ((compatible «rabbi-eliezer-b-hyrcanus» «rabbi-yehoshua-b-hananyah» True True d ∧ compatible «rabbi-eliezer-b-hyrcanus» «rabbi-yehoshua-b-hananyah» False True d) ↔ d) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold compatible at *
  grind

theorem necessity (a s d : Prop) (x : compatible «rabbi-eliezer-b-hyrcanus» «rabbi-yehoshua-b-hananyah» a s d) : (participant «ravina-(i)» = true ∧
     participant «rav-ashi» = true) ∧
    ((¬d → ¬a) ∧ (a → d) ∧ (¬compatible «rabbi-eliezer-b-hyrcanus» «rabbi-yehoshua-b-hananyah» (¬a) s d ↔ ¬d)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold compatible at *
  grind

end Talmud.HangingInference
