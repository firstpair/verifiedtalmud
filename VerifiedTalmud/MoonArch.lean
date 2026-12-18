import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MoonArch
open Catalog
set_option autoImplicit false

def window (p : Person) (d : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (1≤d ∧ d≤7)

def attribution12 : List String := ["וא\"ר", "אחא", "בר", "חנינא", "אמר", "רב", "אסי", "אמר", "רבי", "יוחנן", "עד", "כמה", "מברכין", "על", "החדש", "עד", "שתתמלא", "פגימתה", "וכמה", "אמר", "רבי", "יעקב", "בר", "אידי", "אמר", "רב", "יהודה", "עד", "שבעה", "נהרדעי", "אמרי", "עד", "ששה", "עשר"]

def participant (p : Person) : Bool :=
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((attribution12.drop 1).take 3 = ["אחא", "בר", "חנינא"]) else
  if p = «rav-assi» then decide ((attribution12.drop 5).take 2 = ["רב", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution12.drop 8).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-yaakov-b-idi» then decide ((attribution12.drop 20).take 4 = ["רבי", "יעקב", "בר", "אידי"]) else
  false

theorem extension (d : Nat) : (participant «rabbi-aha-b-rabbi-hanina» = true ∧
     participant «rav-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yaakov-b-idi» = true) ∧
    ((1≤d ∧ d≤16 ∧ ¬window «rav-yehudah-b-yechezkel» d) ↔ 8≤d ∧ d≤16) := by
  refine ⟨by decide, ?_⟩
  unfold window at *
  grind

theorem delay (d k : Nat) (x : window «rav-yehudah-b-yechezkel» d) : (participant «rabbi-aha-b-rabbi-hanina» = true ∧
     participant «rav-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yaakov-b-idi» = true) ∧
    ((¬window «rav-yehudah-b-yechezkel» (d+k) ∧ d+k≤16) ↔ 7-d<k ∧ k≤16-d) := by
  refine ⟨by decide, ?_⟩
  unfold window at *
  grind

end Talmud.MoonArch
