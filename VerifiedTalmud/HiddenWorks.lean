import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HiddenWorks
open Catalog
set_option autoImplicit false

def protection (p : Person) (g s : Prop) := (p=«moses» ∧ s) ∨ (p=«king-david» ∧ g)

def attribution13 : List String := ["דרש", "ר'", "חיננא", "בר", "פפא", "מאי", "דכתיב", "(תהלים", "לג,", "א)", "רננו", "צדיקים", "בה'", "לישרים", "נאוה", "תהלה", "אל", "תקרי", "נאוה", "תהלה", "אלא", "נוה", "תהלה", "זה", "משה", "ודוד", "שלא", "שלטו", "שונאיהם", "במעשיהם"]
def attribution14 : List String := ["דוד", "דכתיב", "(איכה", "ב,", "ט)", "טבעו", "בארץ", "שעריה", "משה", "דאמר", "מר", "משנבנה", "מקדש", "ראשון", "נגנז", "אהל", "מועד", "קרשיו", "קרסיו", "ובריחיו", "ועמודיו", "ואדניו", "היכא", "אמר", "רב", "חסדא", "אמר", "אבימי", "תחת", "מחילות", "של", "היכל"]

def participant (p : Person) : Bool :=
  if p = «rebbi-hananiah-b-pappus» then decide ((attribution13.drop 1).take 4 = ["ר'", "חיננא", "בר", "פפא"]) else
  if p = «rav-chisda» then decide ((attribution14.drop 24).take 2 = ["רב", "חסדא"]) else
  if p = «avimi» then decide ((attribution14.drop 27).take 1 = ["אבימי"]) else
  false

theorem support (g s : Prop) : (participant «rebbi-hananiah-b-pappus» = true ∧
     participant «rav-chisda» = true ∧
     participant «avimi» = true) ∧
    ((protection «moses» g s ∧ protection «king-david» g s) ↔ g ∧ s) := by
  refine ⟨by decide, ?_⟩
  have distinct : «moses» ≠ «king-david» := by decide
  unfold protection at *
  grind

theorem difference (g s : Prop) : (participant «rebbi-hananiah-b-pappus» = true ∧
     participant «rav-chisda» = true ∧
     participant «avimi» = true) ∧
    (¬(protection «moses» g s ↔ protection «king-david» g s) ↔ ¬(g ↔ s)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «moses» ≠ «king-david» := by decide
  unfold protection at *
  grind

end Talmud.HiddenWorks
