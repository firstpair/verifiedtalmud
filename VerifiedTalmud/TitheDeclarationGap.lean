import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TitheDeclarationGap
open Catalog
set_option autoImplicit false

def proper (p : Person) (l d c : Prop) := p=«rabbi-yose-b-chanina» ∧ ((d → l) ∧ (c → d))

def attribution23 : List String := ["משמת", "יוסי", "בן", "יועזר", "כו'", "מאי", "אשכולות", "אמר", "רב", "יהודה", "אמר", "שמואל", "איש", "שהכל", "בו", "יוחנן", "כהן", "גדול", "העביר", "הודיית", "המעשר", "כו'", "מ\"ט", "אמר", "רבי", "יוסי", "בר'", "חנינא", "לפי", "שאין", "נותנין", "אותו", "כתיקונו", "דרחמנא", "אמר", "דיהבי", "ללוים"]

def participant (p : Person) : Bool :=
  if p = «yose-b-yoezer» then decide ((attribution23.drop 1).take 3 = ["יוסי", "בן", "יועזר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution23.drop 8).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((attribution23.drop 11).take 1 = ["שמואל"]) else
  if p = «yochanan-the-high-priest» then decide ((attribution23.drop 15).take 3 = ["יוחנן", "כהן", "גדול"]) else
  false

theorem failure (l d c : Prop) (x : proper «rabbi-yose-b-chanina» l d c) (y : ¬l) : (participant «yose-b-yoezer» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «yochanan-the-high-priest» = true) ∧
    (¬d ∧ ¬c) := by
  refine ⟨by decide, ?_⟩
  unfold proper at *
  grind

theorem limits : (participant «yose-b-yoezer» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «yochanan-the-high-priest» = true) ∧
    (proper «rabbi-yose-b-chanina» True False False ∧ proper «rabbi-yose-b-chanina» True True False) := by
  refine ⟨by decide, ?_⟩
  unfold proper at *
  grind

end Talmud.TitheDeclarationGap
