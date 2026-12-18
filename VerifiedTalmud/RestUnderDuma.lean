import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RestUnderDuma
open Catalog
set_option autoImplicit false

def souls (p : Person) (m d r : Prop) := p=«shmuel-(amora)» ∧ (d ∧ (m ↔ r))

def attribution8 : List String := ["א\"ל", "רבה", "לר\"נ", "של", "בינונים", "מאי", "א\"ל", "איכא", "שכיבנא", "לא", "אמרי", "לכו", "האי", "מילתא", "הכי", "אמר", "שמואל", "אלו", "ואלו", "לדומה", "נמסרין", "הללו", "יש", "להן", "מנוח", "הללו", "אין", "להן", "מנוח", "אמר", "(ליה)", "רב", "מרי", "עתידים", "צדיקים", "דהוו", "עפרא", "דכתיב", "(קהלת", "יב,", "ז)", "וישוב", "העפר", "על", "הארץ", "כשהיה"]

def participant (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((attribution8.drop 0).take 2 = ["א\"ל", "רבה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((attribution8.drop 2).take 1 = ["לר\"נ"]) else
  if p = «duma-angel» then decide ((attribution8.drop 19).take 1 = ["לדומה"]) else
  if p = «rav-mari-b-rachel» then decide ((attribution8.drop 29).take 4 = ["אמר", "(ליה)", "רב", "מרי"]) else
  false

theorem shared (d r s : Prop) (x : souls «shmuel-(amora)» True d r) (y : souls «shmuel-(amora)» False d s) : (participant «rabbah-b-nachmani» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «duma-angel» = true ∧
     participant «rav-mari-b-rachel» = true) ∧
    (r ∧ ¬s ∧ ¬(d → s)) := by
  refine ⟨by decide, ?_⟩
  unfold souls at *
  grind

theorem diagnosis (m d r : Prop) (x : souls «shmuel-(amora)» m d r) : (participant «rabbah-b-nachmani» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «duma-angel» = true ∧
     participant «rav-mari-b-rachel» = true) ∧
    (souls «shmuel-(amora)» (¬m) d (¬r) ∧ ¬souls «shmuel-(amora)» (¬m) d r) := by
  refine ⟨by decide, ?_⟩
  unfold souls at *
  grind

end Talmud.RestUnderDuma
