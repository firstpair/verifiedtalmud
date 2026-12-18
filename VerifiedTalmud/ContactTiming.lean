import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ContactTiming
open Catalog
set_option autoImplicit false

def purifies (p : Person) (o f : Prop) := p=«rava» ∧ o ∧ ¬f

def attribution2 : List String := ["אזל", "רב", "גביהה", "מבי", "כתיל", "אמרה", "לשמעתא", "קמיה", "דרב", "אשי", "מ\"ש", "טמאין", "מעיקרא", "דלא", "דאמרינן", "איידי", "דמיא", "יקירי", "שכני", "תתאי", "ופירא", "קפי", "מלעיל", "ולא", "קא", "סלקא", "להו", "השקה", "למיא", "א\"ה", "טהורים", "ולבסוף", "נטמאו", "נמי"]

def participant (p : Person) : Bool :=
  if p = «rav-geviha-of-bei-katil» then decide ((attribution2.drop 1).take 4 = ["רב", "גביהה", "מבי", "כתיל"]) else
  if p = «rav-ashi» then decide ((attribution2.drop 8).take 2 = ["דרב", "אשי"]) else
  false

theorem history (o f : Prop) : (participant «rav-geviha-of-bei-katil» = true ∧
     participant «rav-ashi» = true) ∧
    ((purifies «rava» o f ↔ purifies «rava» (¬o) f) ↔ f) := by
  refine ⟨by decide, ?_⟩
  unfold purifies at *
  grind

theorem objection (o : Prop) : (participant «rav-geviha-of-bei-katil» = true ∧
     participant «rav-ashi» = true) ∧
    (¬∃ r, (purifies «rava» o False ↔ r) ∧ (purifies «rava» (¬o) False ↔ r)) := by
  refine ⟨by decide, ?_⟩
  unfold purifies at *
  grind

end Talmud.ContactTiming
