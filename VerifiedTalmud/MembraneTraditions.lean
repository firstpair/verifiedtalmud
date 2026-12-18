import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MembraneTraditions
open Catalog
set_option autoImplicit false

def version (p : Person) (r u i : Prop) := p=«rav» ∧ (u ∧ (r → i))

def attribution14 : List String := ["ניקב", "קרום", "של", "מוח:", "רב", "ושמואל", "דאמרי", "תרוייהו", "קרמא", "עילאה", "אע\"ג", "דלא", "אינקיב", "תתאה", "ואמרי", "לה", "עד", "דאינקיב", "תתאה", "אמר", "רבי", "שמואל", "בר", "נחמני", "וסימניך", "חייתא", "דמתנח", "ביה", "מוחא"]

def participant (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((attribution14.drop 5).take 1 = ["ושמואל"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((attribution14.drop 20).take 4 = ["רבי", "שמואל", "בר", "נחמני"]) else
  false

theorem gap (u i : Prop) : (participant «shmuel-(amora)» = true ∧
     participant «rabbi-shmuel-b-nahmani» = true) ∧
    ((version «rav» False u i ∧ ¬ version «rav» True u i) ↔ u ∧ ¬i) := by
  refine ⟨by decide, ?_⟩
  unfold version at *
  grind

theorem test (r i : Prop) : (participant «shmuel-(amora)» = true ∧
     participant «rabbi-shmuel-b-nahmani» = true) ∧
    ((version «rav» r True i ∧ ¬ version «rav» r True False) ↔ r ∧ i) := by
  refine ⟨by decide, ?_⟩
  unfold version at *
  grind

end Talmud.MembraneTraditions
