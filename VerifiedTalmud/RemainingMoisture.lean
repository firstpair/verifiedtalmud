import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RemainingMoisture
open Catalog
set_option autoImplicit false

def blocked (p : Person) (t f : Prop) := p=«rav-ashi» ∧ t ∨ f

def attribution8 : List String := ["נמצאת", "בפרש", "הכל", "טהור", "וניהדר", "פרש", "וניטמייה", "לבשר", "אמר", "רב", "אדא", "בר", "אהבה", "בפרש", "עבה", "רב", "אשי", "אמר", "אפי'", "תימא", "בפרש", "רכה", "משום", "דהוי", "משקה", "סרוח"]

def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((attribution8.drop 9).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem gap (t f : Prop) : (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    (blocked «rav-ashi» t f ∧ ¬t ↔ f ∧ ¬t) := by
  refine ⟨by decide, ?_⟩
  unfold blocked at *
  grind

theorem contrast (t f : Prop) : (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    (¬blocked «rav-ashi» (¬t) (¬f) ↔ t ∧ f) := by
  refine ⟨by decide, ?_⟩
  unfold blocked at *
  grind

end Talmud.RemainingMoisture
