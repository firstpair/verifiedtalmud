import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MoonDay
open Catalog
set_option autoImplicit false

def exclusive (m l s : Prop) := (m ∧ l ∧ ¬s)

def attribution3 : List String := ["אמרה", "לפניו", "רבש\"ע", "הואיל", "ואמרתי", "לפניך", "דבר", "הגון", "אמעיט", "את", "עצמי", "אמר", "לה", "לכי", "ומשול", "ביום", "ובלילה", "אמרה", "ליה", "מאי", "רבותיה", "דשרגא", "בטיהרא", "מאי", "אהני", "אמר", "לה", "זיל", "לימנו", "בך", "ישראל", "ימים", "ושנים", "אמרה", "ליה", "יומא", "נמי", "אי", "אפשר", "דלא", "מנו", "ביה", "תקופותא", "דכתיב", "(בראשית", "א,", "יד)", "והיו", "לאותות", "ולמועדים", "ולימים", "ושנים", "זיל", "ליקרו", "צדיקי", "בשמיך", "(עמוס", "ז,", "ב)", "יעקב", "הקטן", "שמואל", "הקטן", "(שמואל", "א", "יז,", "יד)", "דוד", "הקטן"]

def participant (p : Person) : Bool :=
  if p = «amos» then decide ((attribution3.drop 56).take 1 = ["(עמוס"]) else
  if p = «jacob» then decide ((attribution3.drop 59).take 2 = ["יעקב", "הקטן"]) else
  if p = «shmuel-the-little» then decide ((attribution3.drop 61).take 2 = ["שמואל", "הקטן"]) else
  if p = «king-david» then decide ((attribution3.drop 67).take 2 = ["דוד", "הקטן"]) else
  false

theorem seasons (m l s : Prop) (x : s) : (participant «amos» = true ∧
     participant «jacob» = true ∧
     participant «shmuel-the-little» = true ∧
     participant «king-david» = true) ∧
    (¬exclusive m l s ∧ ¬exclusive True l s) := by
  refine ⟨by decide, ?_⟩
  unfold exclusive at *
  grind

theorem joint (m l : Prop) (x : m ∧ l) : (participant «amos» = true ∧
     participant «jacob» = true ∧
     participant «shmuel-the-little» = true ∧
     participant «king-david» = true) ∧
    (exclusive m l False ∧ ¬exclusive m l True) := by
  refine ⟨by decide, ?_⟩
  unfold exclusive at *
  grind

end Talmud.MoonDay
