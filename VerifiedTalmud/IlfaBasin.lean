import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.IlfaBasin
open Catalog
set_option autoImplicit false

def overnight (p : Person) (h w : Prop) := p=«ilfa» ∧ ((h → w) ∧ (¬h → ¬w))

def attribution2 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "רבי", "יוחנן", "בעי", "אילפא", "לדברי", "האומר", "אין", "לינה", "מועלת", "בקידוש", "ידים", "ורגלים", "מי", "כיור", "מהו", "שיפסלו", "מי", "אמרינן", "הני", "למאי", "לקידוש", "ידים", "ורגלים", "קידוש", "ידים", "ורגלים", "גופייהו", "לא", "פסול", "בהו", "לינה", "או", "דלמא", "כיון", "דקדוש", "להו", "בכלי", "שרת", "מיפסלי"]
def attribution3 : List String := ["כי", "אתא", "רבין", "אמר", "רבי", "ירמיה", "אמר", "רבי", "אמי", "אמר", "ר'", "יוחנן", "הדר", "פשיט", "אילפא", "כמחלוקת", "בזו", "כך", "מחלוקת", "בזו"]

def participant (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((attribution2.drop 2).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution2.drop 5).take 2 = ["רבי", "יוחנן"]) else
  if p = «ravin» then decide ((attribution3.drop 2).take 1 = ["רבין"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution3.drop 4).take 2 = ["רבי", "ירמיה"]) else
  if p = «rabbi-ammi» then decide ((attribution3.drop 7).take 2 = ["רבי", "אמי"]) else
  false

theorem vessel (h w : Prop) (x : overnight «ilfa» h w) : (participant «rav-dimi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «ravin» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-ammi» = true) ∧
    ((¬w ↔ ¬h) ∧ (w → h)) := by
  refine ⟨by decide, ?_⟩
  unfold overnight at *
  grind

theorem difference (h w : Prop) (x : overnight «ilfa» h w) : (participant «rav-dimi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «ravin» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-ammi» = true) ∧
    (overnight «ilfa» (¬h) (¬w) ∧ ¬overnight «ilfa» (¬h) w) := by
  refine ⟨by decide, ?_⟩
  unfold overnight at *
  by_cases k : h <;> grind

end Talmud.IlfaBasin
