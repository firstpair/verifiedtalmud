import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NursingDayLimit
open Catalog
set_option autoImplicit false

def served (p : Person) (m l : Nat) := p=«rav-ashi» ∧ (0<m ∧ m≤l)

def attribution18 : List String := ["תנן", "כמה", "היא", "מניקתו", "שתי", "שנים", "רבי", "יהודה", "אומר", "שמנה", "עשר", "חדש", "בשלמא", "לרבא", "ניחא", "אלא", "לרב", "אשי", "למה", "לי", "שתי", "שנים", "למה", "לי", "שמנה", "עשר", "חדש", "ביום", "אחד", "סגי"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution18.drop 13).take 1 = ["לרבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution18.drop 6).take 2 = ["רבי", "יהודה"]) else
  false

theorem divide (m : Nat) : (participant «rava» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    ((served «rav-ashi» m 24 ∧ ¬served «rav-ashi» m 18) ↔ 18<m ∧ m≤24) := by
  refine ⟨by decide, ?_⟩
  unfold served at *
  grind

theorem latest (m : Nat) (x : served «rav-ashi» m 18) : (participant «rava» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (served «rav-ashi» (m+6) 24 ∧ ¬served «rav-ashi» (m+6) 18 ↔ m>12) := by
  refine ⟨by decide, ?_⟩
  unfold served at *
  grind

end Talmud.NursingDayLimit
