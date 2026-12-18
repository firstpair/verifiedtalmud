import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FutureRent
open Catalog
set_option autoImplicit false

def account (p : Person) (h f r : Prop) := p=«rabbi-meir» ∧ (¬h ∧ (r → f))

def attribution4 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "הא", "מני", "ר\"מ", "היא", "דאמר", "אדם", "מקדיש", "דבר", "שלא", "בא", "לעולם", "איכא", "דאמרי", "א\"ל", "רב", "פפא", "לאביי", "ואמרי", "לה", "רב", "מרי", "בר", "חמא", "לרב", "חסדא", "כמאן", "כר\"מ", "דאמר", "אדם", "מקדיש", "דבר", "שלא", "בא", "לעולם", "אמר", "ליה", "ואלא", "כמאן:"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution4.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution4.drop 3).take 3 = ["אמר", "רב", "הא"]) else
  if p = «rav-pappa» then decide ((attribution4.drop 19).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((attribution4.drop 21).take 1 = ["לאביי"]) else
  if p = «rav-mari-bar-hama» then decide ((attribution4.drop 24).take 4 = ["רב", "מרי", "בר", "חמא"]) else
  if p = «rav-chisda» then decide ((attribution4.drop 28).take 2 = ["לרב", "חסדא"]) else
  false

theorem requirement (h f r : Prop) (x : account «rabbi-meir» h f r) (a : r) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rav-pappa» = true ∧
     participant «abaye» = true ∧
     participant «rav-mari-bar-hama» = true ∧
     participant «rav-chisda» = true) ∧
    (f ∧ ¬h ∧ ¬(f → h)) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

theorem limited (h f : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rav-pappa» = true ∧
     participant «abaye» = true ∧
     participant «rav-mari-bar-hama» = true ∧
     participant «rav-chisda» = true) ∧
    ((account «rabbi-meir» h f False ∧ account «rabbi-meir» h f True) ↔ ¬h ∧ f) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

end Talmud.FutureRent
