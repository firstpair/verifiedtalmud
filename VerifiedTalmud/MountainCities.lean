import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MountainCities
open Catalog
set_option autoImplicit false

def population (p : Person) (e t : Nat) := p=«rabbi-yochanan-b-napacha» ∧ t=(600000-3)*e+3*(e+e)

def attribution11 : List String := ["(איכה", "ב,", "ב)", "בלע", "ה'", "ולא", "חמל", "את", "כל", "נאות", "יעקב", "כי", "אתא", "רבין", "אמר", "רבי", "יוחנן", "אלו", "ששים", "רבוא", "עיירות", "שהיו", "לו", "לינאי", "המלך", "בהר", "המלך", "דאמר", "רב", "יהודה", "אמר", "רב", "אסי", "ששים", "רבוא", "עיירות", "היו", "לו", "לינאי", "המלך", "בהר", "המלך", "וכל", "אחת", "ואחת", "היו", "בה", "כיוצאי", "מצרים", "חוץ", "משלש", "שהיו", "בהן", "כפלים", "כיוצאי", "מצרים"]

def participant (p : Person) : Bool :=
  if p = «ravin» then decide ((attribution11.drop 13).take 1 = ["רבין"]) else
  if p = «yannai» then decide ((attribution11.drop 20).take 5 = ["עיירות", "שהיו", "לו", "לינאי", "המלך"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution11.drop 28).take 2 = ["רב", "יהודה"]) else
  if p = «rav-asi-tur-malka» then decide ((attribution11.drop 31).take 2 = ["רב", "אסי"]) else
  if p = «jacob» then decide ((attribution11.drop 10).take 1 = ["יעקב"]) else
  false

theorem extras (e t : Nat) (h : population «rabbi-yochanan-b-napacha» e t) : (participant «ravin» = true ∧
     participant «yannai» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-asi-tur-malka» = true ∧
     participant «jacob» = true) ∧
    (t=600003*e ∧ t-600000*e=3*e) := by
  refine ⟨by decide, ?_⟩
  unfold population at *
  grind

theorem inverse (e t f u : Nat) (x : population «rabbi-yochanan-b-napacha» e t) (y : population «rabbi-yochanan-b-napacha» f u) : (participant «ravin» = true ∧
     participant «yannai» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-asi-tur-malka» = true ∧
     participant «jacob» = true) ∧
    ((t=u ↔ e=f) ∧ (t<u ↔ e<f)) := by
  refine ⟨by decide, ?_⟩
  unfold population at *
  grind

end Talmud.MountainCities
