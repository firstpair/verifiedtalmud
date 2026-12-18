import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 103a:17. The exclusion in Rabbi Yose son of Rabbi Yehuda’s teaching is narrowed to a deceased convert without heirs.
MODEL: Track the stated exception only, contrasting it with exclusion by status alone.
-/
namespace Talmud.HeirlessConvertException
open Catalog

def test (v : Person) (c d h : Prop) := v=«rabbi-yose-b-yehudah» ∧ (c ∧ d ∧ ¬h)

def attribution17 : List String := ["רבי", "יוסי", "ברבי", "יהודה", "אומר", "פרט", "לעולת", "גרים", "אמר", "ליה", "רב", "סימאי", "בר", "חילקאי", "לרבינא", "אטו", "גר", "לאו", "איש", "הוא", "אמר", "ליה", "פרט", "לגר", "שמת", "ואין", "לו", "יורשים"]

def participant (p : Person) : Bool :=
  if p = «rav-simai-bar-hilkai» then decide ((attribution17.drop 10).take 4 = ["רב", "סימאי", "בר", "חילקאי"]) else
  if p = «ravina-unspecified» then decide ((attribution17.drop 14).take 1 = ["לרבינא"]) else
  false

theorem criterion (c d h : Prop) :
    (participant «rav-simai-bar-hilkai» = true ∧
     participant «ravina-unspecified» = true) ∧
    (c ∧ ¬test «rabbi-yose-b-yehudah» c d h ↔ c ∧ (¬d ∨ h)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (c h : Prop) :
    (participant «rav-simai-bar-hilkai» = true ∧
     participant «ravina-unspecified» = true) ∧
    ((test «rabbi-yose-b-yehudah» c False h ↔ test «rabbi-yose-b-yehudah» c True h) ↔ (c → h)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.HeirlessConvertException
