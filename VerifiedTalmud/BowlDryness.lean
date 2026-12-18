import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BowlDryness
open Catalog
set_option autoImplicit false

def dry (p : Person) (b f : Prop) := p=«shmuel-(amora)» ∧ b ∧ f

def attribution6 : List String := ["א\"ל", "רב", "אחא", "מדפתי", "לרבינא", "מנחה", "לחה", "היא", "א\"ל", "לא", "נצרכא", "אלא", "ליבש", "שבה", "(דהיינו", "לבונה"]

def participant (p : Person) : Bool :=
  if p = «rav-aha-of-difti» then decide ((attribution6.drop 1).take 3 = ["רב", "אחא", "מדפתי"]) else
  if p = «ravina-(i)» then decide ((attribution6.drop 4).take 1 = ["לרבינא"]) else
  false

theorem distinguish (b f : Prop) (h : dry «shmuel-(amora)» b f) : (participant «rav-aha-of-difti» = true ∧
     participant «ravina-(i)» = true) ∧
    (¬dry «shmuel-(amora)» (¬b) f ∧ ¬dry «shmuel-(amora)» b (¬f) ∧ f) := by
  refine ⟨by decide, ?_⟩
  unfold dry at *
  grind

theorem witness (b f g : Prop) : (participant «rav-aha-of-difti» = true ∧
     participant «ravina-(i)» = true) ∧
    (dry «shmuel-(amora)» b (f ∨ g) ↔ dry «shmuel-(amora)» b f ∨ dry «shmuel-(amora)» b g) := by
  refine ⟨by decide, ?_⟩
  unfold dry at *
  grind

end Talmud.BowlDryness
