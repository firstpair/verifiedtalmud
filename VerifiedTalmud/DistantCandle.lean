import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DistantCandle
open Catalog
set_option autoImplicit false

def visible (p : Person) (v n : Prop) := p=«rav» ∧ v ∧ n

def attribution2 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "לא", "יאותו", "יאותו", "ממש", "אלא", "כל", "שאילו", "עומד", "בקרוב", "ומשתמש", "לאורה", "ואפילו", "ברחוק", "מקום", "וכן", "אמר", "רב", "אשי", "ברחוק", "מקום", "שנינו"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution2.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav-ashi» then decide ((attribution2.drop 21).take 2 = ["רב", "אשי"]) else
  false

theorem challenge (v n a : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-ashi» = true) ∧
    (visible «rav» v n ∧ ¬(v ∧ a) ↔ v ∧ n ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  unfold visible at *
  grind

theorem dim (v n : Prop) (x : v) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-ashi» = true) ∧
    ((¬visible «rav» v n ↔ ¬n) ∧ ¬visible «rav» (¬v) n) := by
  refine ⟨by decide, ?_⟩
  unfold visible at *
  grind

end Talmud.DistantCandle
