import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RoofDisputeScope
open Catalog
set_option autoImplicit false

def versions (p : Person) (c e : Prop) := p=«rav-huna» ∧ ¬c ∧ e ∨ p=«rav-nachman-b-yaakov» ∧ c

def attribution7 : List String := ["אמר", "רב", "הונא", "מחלוקת", "על", "שפת", "הגג", "דר'", "יעקב", "סבר", "אמרינן", "גוד", "אסיק", "מחיצתא", "ורבנן", "סברי", "לא", "אמרינן", "גוד", "אסיק", "מחיצתא", "אבל", "באמצע", "הגג", "דברי", "הכל", "פסולה", "ורב", "נחמן", "אמר", "באמצע", "הגג", "מחלוקת"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-sukkah-posts» then decide ((attribution7.drop 7).take 2 = ["דר'", "יעקב"]) else
  false

theorem reject (c e g : Prop) (y : g) (z : g → c) : (participant «rabbi-yaakov-sukkah-posts» = true) ∧
    (¬versions «rav-huna» c e ∧ versions «rav-nachman-b-yaakov» c e) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav-huna» ≠ «rav-nachman-b-yaakov» := by decide
  unfold versions at *
  grind

theorem survives : (participant «rabbi-yaakov-sukkah-posts» = true) ∧
    (versions «rav-nachman-b-yaakov» True False ∧ versions «rav-nachman-b-yaakov» True True ∧ ¬versions «rav-huna» True True) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav-huna» ≠ «rav-nachman-b-yaakov» := by decide
  unfold versions at *
  grind

end Talmud.RoofDisputeScope
