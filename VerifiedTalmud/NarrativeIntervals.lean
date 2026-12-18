import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NarrativeIntervals
open Catalog

/- SOURCE: Niddah 27a:2–3.
MODELING: Keep the ten-day narrative and the twenty-three or twenty-four day reports separate. Compare elapsed intervals between ordered events as textual evidence only. -/

def interval (p : Person) (start stop : Nat) :=
 (p=«shmuel-(amora)» ∧ stop=start+10) ∨ (p=«rabbi-yochanan-b-napacha» ∧ stop=start+23) ∨ (p=«rav-yosef-b-chiyya» ∧ stop=start+24)

def attribution2 : List String := ["אמר", "רבה", "בר", "שילא", "אמר", "רב", "מתנה", "אמר", "שמואל", "מעשה", "ותלו", "את", "השליא", "בולד", "עד", "עשרה", "ימים", "ולא", "אמרו", "תולין", "אלא", "בשליא", "הבאה", "אחר", "הולד"]
def attribution3 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "מעשה", "ותלו", "את", "השליא", "בולד", "עד", "כ\"ג", "ימים", "אמר", "ליה", "רב", "יוסף", "עד", "כ\"ד", "אמרת", "לן"]

def participant (p : Person) : Bool :=
  if p = «rabba-bar-sheila» then decide ((attribution2.drop 1).take 3 = ["רבה", "בר", "שילא"]) else
  if p = «rav-matenah» then decide ((attribution2.drop 5).take 2 = ["רב", "מתנה"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((attribution3.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem correction (s a b : Nat) (h : interval «rabbi-yochanan-b-napacha» s a) (k : interval «rav-yosef-b-chiyya» s b) : (participant «rabba-bar-sheila» = true ∧
     participant «rav-matenah» = true ∧
     participant «rabbah-bar-bar-chanah» = true) ∧
    (b=a+1) := by
  refine ⟨by decide, ?_⟩
  have x : «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» := by decide
  have y : «rav-yosef-b-chiyya» ≠ «shmuel-(amora)» := by decide
  have z : «rabbi-yochanan-b-napacha» ≠ «rav-yosef-b-chiyya» := by decide
  unfold interval at *; grind

theorem difference (s a b : Nat) (h : interval «rabbi-yochanan-b-napacha» s a) (k : interval «shmuel-(amora)» s b) : (participant «rabba-bar-sheila» = true ∧
     participant «rav-matenah» = true ∧
     participant «rabbah-bar-bar-chanah» = true) ∧
    (a=b+13) := by
  refine ⟨by decide, ?_⟩
  have x : «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» := by decide
  have y : «rav-yosef-b-chiyya» ≠ «shmuel-(amora)» := by decide
  have z : «rabbi-yochanan-b-napacha» ≠ «rav-yosef-b-chiyya» := by decide
  unfold interval at *; grind

end Talmud.NarrativeIntervals
