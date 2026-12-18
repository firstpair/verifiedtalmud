import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ResponsiveReturn
open Catalog
set_option autoImplicit false

def reply (p : Person) (i r : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ (r ↔ i) ∨ p=«rabbi-yehoshua-b-hananyah» ∧ (¬i → r)

def attribution14 : List String := ["אמר", "רב", "כלו", "כל", "הקיצין", "ואין", "הדבר", "תלוי", "אלא", "בתשובה", "ומעשים", "טובים", "ושמואל", "אמר", "דיו", "לאבל", "שיעמוד", "באבלו", "כתנאי", "ר'", "אליעזר", "אומר", "אם", "ישראל", "עושין", "תשובה", "נגאלין", "ואם", "לאו", "אין", "נגאלין", "אמר", "ליה", "רבי", "יהושע", "אם", "אין", "עושין", "תשובה", "אין", "נגאלין", "אלא", "הקב\"ה", "מעמיד", "להן", "מלך", "שגזרותיו", "קשות", "כהמן", "וישראל", "עושין", "תשובה", "ומחזירן", "למוטב"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution14.drop 0).take 3 = ["אמר", "רב", "כלו"]) else
  if p = «shmuel-(amora)» then decide ((attribution14.drop 12).take 1 = ["ושמואל"]) else
  if p = «haman» then decide ((attribution14.drop 48).take 1 = ["כהמן"]) else
  false

theorem futureTurn (i r : Prop) (x : ¬i) : (participant «rav» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «haman» = true) ∧
    ((reply «rabbi-eliezer-b-hyrcanus» i r ↔ ¬r) ∧ (reply «rabbi-yehoshua-b-hananyah» i r ↔ r)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold reply at *
  grind

theorem reconcile (i r : Prop) (x : reply «rabbi-yehoshua-b-hananyah» i r) (y : ¬i) : (participant «rav» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «haman» = true) ∧
    (reply «rabbi-eliezer-b-hyrcanus» True r ∧ ¬reply «rabbi-eliezer-b-hyrcanus» i r) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold reply at *
  grind

end Talmud.ResponsiveReturn
