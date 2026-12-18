import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 49b:15-18. Abaye preserves the reversal of egg and olive thresholds between return and zimmun.
MODEL: Use ordered symbolic volumes and the positions as stated before Rabbi Yoḥanan’s emendation.
-/
namespace Talmud.ReversedMeasures
open Catalog

def test (v : Person) (z : Prop) (olive egg amount : Nat) := ((v=«rabbi-meir» ↔ z) ∧ olive≤amount) ∨ (¬(v=«rabbi-meir» ↔ z) ∧ egg≤amount)

def attribution16 : List String := ["אמר", "רבי", "יוחנן", "מוחלפת", "השיטה"]
def attribution17 : List String := ["אביי", "אמר", "לעולם", "לא", "תיפוך", "התם", "בקראי", "פליגי", "הכא", "בסברא", "פליגי", "התם", "בקראי", "פליגי", "רבי", "מאיר", "סבר", "(דברים", "ח,", "י)", "ואכלת", "זו", "אכילה", "ושבעת", "זו", "שתיה", "ואכילה", "בכזית", "ורבי", "יהודה", "סבר", "ואכלת", "ושבעת", "אכילה", "שיש", "בה", "שביעה", "ואיזו", "זו", "בכביצה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution16.drop 1).take 2 = ["רבי", "יוחנן"]) else
  if p = «abaye» then decide ((attribution17.drop 0).take 1 = ["אביי"]) else
  false

theorem exchange (z : Prop) (o e a : Nat) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «abaye» = true) ∧
    (test «rabbi-meir» z o e a ↔ test «rabbi-yehudah-b-ilai» (¬z) o e a) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem interval (o e a : Nat) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «abaye» = true) ∧
    ((test «rabbi-meir» True o e a ∧ ¬test «rabbi-meir» False o e a) ↔ o≤a ∧ a<e) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ReversedMeasures
