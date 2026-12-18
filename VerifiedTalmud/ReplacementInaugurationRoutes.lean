import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 12a:9-11. Abaye proposes a service in the eight garments for the replacement after the morning offering.
MODEL: Track morning service, a distinctive belt, or the proposed combination of eight garments and service as candidate inauguration routes.
-/
namespace Talmud.ReplacementInaugurationRoutes
open Catalog

def test (v : Person) (m b g s : Prop) := v=«abaye» ∧ (m ∨ b ∨ g ∧ s)

def attribution10 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "באבנט", "הניחא", "למאן", "דאמר", "אבנטו.", "של", "כהן", "גדול", "זה", "הוא", "אבנטו", "של", "כהן", "הדיוט", "אלא", "למאן", "דאמר", "אבנטו", "של", "כהן", "גדול", "לא", "זהו", "אבנטו", "של", "כהן", "הדיוט", "מאי", "איכא", "למימר"]
def attribution11 : List String := ["אמר", "אביי", "לובש", "שמונה", "ומהפך", "בצינורא", "וכדרב", "הונא", "דאמר", "רב", "הונא", "זר", "שהפך", "בצינורא", "חייב", "מיתה", "ורב", "פפא", "אמר"]

def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((attribution10.drop 1).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  if p = «rav-huna» then decide ((attribution11.drop 6).take 2 = ["וכדרב", "הונא"]) else
  if p = «rav-pappa» then decide ((attribution11.drop 16).take 2 = ["ורב", "פפא"]) else
  false

theorem criterion (m b g s : Prop) :
    (participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-pappa» = true) ∧
    (test «abaye» m b g s ∧ ¬test «abaye» m b False s ↔ ¬m ∧ ¬b ∧ g ∧ s) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (m g s : Prop) :
    (participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-pappa» = true) ∧
    ((test «abaye» m True g s ↔ test «abaye» m False g s) ↔ m ∨ g ∧ s) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ReplacementInaugurationRoutes
