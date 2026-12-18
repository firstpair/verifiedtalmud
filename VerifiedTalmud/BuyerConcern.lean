import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BuyerConcern
open Catalog
set_option autoImplicit false

def objection (p : Person) (v d e : Prop) := p=«rabbi-chiyya» ∧ (v ∧ (v → d) ∧ (e → d))

def attribution14 : List String := ["רבי", "חנינא", "בריה", "דרב", "איקא", "אמר", "כי", "קתני", "מידי", "דלא", "הדר", "לברייתו", "מידי", "דהדר", "לברייתו", "לא", "קתני", "רבינא", "אמר", "כי", "קתני", "מידי", "דקפיד", "עליה", "זבינא", "מידי", "דלא", "קפיד", "עליה", "זבינא", "לא", "קתני"]

def participant (p : Person) : Bool :=
  if p = «rav-hanina-b-rav-ika» then decide ((attribution14.drop 0).take 5 = ["רבי", "חנינא", "בריה", "דרב", "איקא"]) else
  if p = «ravina-unspecified» then decide ((attribution14.drop 17).take 1 = ["רבינא"]) else
  false

theorem defeats (v d e : Prop) (a : objection «rabbi-chiyya» v d e) : (participant «rav-hanina-b-rav-ika» = true ∧
     participant «ravina-unspecified» = true) ∧
    (¬(¬d ∧ ¬e)) := by
  refine ⟨by decide, ?_⟩
  unfold objection at *
  grind

theorem revised : (participant «rav-hanina-b-rav-ika» = true ∧
     participant «ravina-unspecified» = true) ∧
    (objection «rabbi-chiyya» True True False ∧ objection «rabbi-chiyya» True True True) := by
  refine ⟨by decide, ?_⟩
  unfold objection at *
  grind

end Talmud.BuyerConcern
