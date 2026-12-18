import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AcceleratedCooking
open Catalog
set_option autoImplicit false

def faster (p : Person) (a b : Nat) := p=«shmuel-(amora)» ∧ (0<b ∧ b<a)

def attribution10 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "הניח", "ישראל", "בשר", "על", "גבי", "גחלים", "ובא", "עובד", "כוכבים", "והפך", "בו", "מותר", "היכי", "דמי", "אילימא", "דאי", "לא", "הפך", "ביה", "הוה", "בשיל", "פשיטא", "אלא", "לאו", "דאי", "לא", "הפך", "לא", "הוה", "בשיל", "אמאי", "מותר", "בישולי", "של", "עובדי", "כוכבים", "נינהו"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution10.drop 1).take 2 = ["רב", "יהודה"]) else
  false

theorem distinguish (a b t : Nat) (x : faster «shmuel-(amora)» a b) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    ((b≤t ∧ ¬a≤t) ↔ (b≤t ∧ t-b<a-b)) := by
  refine ⟨by decide, ?_⟩
  unfold faster at *
  grind

theorem actual (t : Nat) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    ((faster «shmuel-(amora)» 2 1 ∧ 1≤t ∧ t<2) ↔ t=1) := by
  refine ⟨by decide, ?_⟩
  unfold faster at *
  grind

end Talmud.AcceleratedCooking
