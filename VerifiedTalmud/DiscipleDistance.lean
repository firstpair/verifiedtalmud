import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DiscipleDistance
open Catalog
set_option autoImplicit false

def report (p : Person) (u e : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (u=3 ∧ e=0)

def attribution18 : List String := ["ואמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "אותו", "תלמיד", "יהודה", "בן", "גוריא", "שמו", "והיה", "רחוק", "ממנו", "שלש", "פרסאות"]

def participant (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((attribution18.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «yehuda-ben-gurya» then decide ((attribution18.drop 10).take 3 = ["יהודה", "בן", "גוריא"]) else
  false

theorem distinction (u e : Nat) (h : report «rabbi-yochanan-b-napacha» u e) : (participant «rabbah-bar-bar-chanah» = true ∧
     participant «yehuda-ben-gurya» = true) ∧
    (e<u ∧ u-e=3) := by
  refine ⟨by decide, ?_⟩
  unfold report at *
  grind

theorem travel (u e r : Nat) (x : report «rabbi-yochanan-b-napacha» u e) (a : u≤e+r) : (participant «rabbah-bar-bar-chanah» = true ∧
     participant «yehuda-ben-gurya» = true) ∧
    (3≤r ∧ (r=3 ↔ r+e=u)) := by
  refine ⟨by decide, ?_⟩
  unfold report at *
  grind

end Talmud.DiscipleDistance
