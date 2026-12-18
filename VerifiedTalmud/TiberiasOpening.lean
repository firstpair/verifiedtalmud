import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TiberiasOpening
open Catalog
set_option autoImplicit false

/- Square balcony, central four-handbreadth opening. Integral
   dimensions in handbreadths, six per cubit. -/
def exceptionAt (p : Person) (tiberias : Prop) (side : Nat) :=
  p = «rebbi-yose-b-zemina» ∧ tiberias ∧ 4*6 ≤ side

def attribution18 : List String := ["אמר", "ר'", "יוחנן", "משום", "רבי", "יוסי", "בן", "זימרא", "לא", "התיר", "רבי", "חנניא", "בן", "עקביא", "אלא", "בימה", "של", "טבריא", "הואיל", "ויש", "לה", "אוגנים", "ועיירות", "וקרפיפות", "מקיפות", "אותה", "אבל", "בשאר", "מימות", "לא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution18.drop 1).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-hananyah-b-akabia» then decide ((attribution18.drop 10).take 4 = ["רבי", "חנניא", "בן", "עקביא"]) else
  false

theorem margins (t : Prop) (m : Nat) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-hananyah-b-akabia» = true) ∧
    (exceptionAt «rebbi-yose-b-zemina» t (m+4+m) ↔ t ∧ 10≤m) := by
  refine ⟨by decide, ?_⟩
  simp [exceptionAt]
  omega

theorem displaced (a b : Nat) (h : a+4+b=24) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-hananyah-b-akabia» = true) ∧
    (exceptionAt «rebbi-yose-b-zemina» True (a+4+b) ∧
    ((10≤a ∧ 10≤b) ↔ a=b)) := by
  refine ⟨by decide, ?_⟩
  simp [exceptionAt]
  omega

end Talmud.TiberiasOpening
