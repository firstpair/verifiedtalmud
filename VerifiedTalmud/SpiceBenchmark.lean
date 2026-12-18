import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SpiceBenchmark
open Catalog

/- SOURCE: Chullin 97b:8–9.
MODELING: Model Yohanan’s onion and leek benchmark and Abba’s proposed stronger comparison as symbolic detection cutoffs. Higher dilution is represented by larger numbers. -/

def concern (p : Person) (d onion pepper : Nat) := (p=«rabbi-yochanan-b-napacha» ∧ d≤onion) ∨ (p=«rabbi-abba» ∧ d≤pepper)

def attribution8 : List String := ["אמר", "רבי", "אבהו", "אמר", "רבי", "יוחנן", "כל", "איסורין", "שבתורה", "משערינן", "כאילו", "הן", "בצל", "וקפלוט"]
def attribution9 : List String := ["אמר", "ליה", "רבי", "אבא", "לאביי", "ולשערינהו", "בפלפלין", "ותבלין", "דאפילו", "באלף", "לא", "בטלין", "א\"ל", "שיערו", "חכמים", "דאין", "נותן", "טעם", "באיסורין", "יותר", "מבצל", "וקפלוט"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution8.drop 1).take 2 = ["רבי", "אבהו"]) else
  if p = «abaye» then decide ((attribution9.drop 4).take 1 = ["לאביי"]) else
  false

theorem gap (d a b : Nat) : (participant «rabbi-abahu» = true ∧
     participant «abaye» = true) ∧
    (concern «rabbi-abba» d a b ∧ ¬concern «rabbi-yochanan-b-napacha» d a b ↔ a<d ∧ d≤b) := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-abba» := by decide
  unfold concern; grind

theorem exampleCase (a b : Nat) (h : 1000≤b) : (participant «rabbi-abahu» = true ∧
     participant «abaye» = true) ∧
    ((concern «rabbi-abba» 1000 a b ∧ ¬concern «rabbi-yochanan-b-napacha» 1000 a b) ↔ a<1000) := by
  refine ⟨by decide, ?_⟩
  rw [(gap _ _ _).2]; omega

end Talmud.SpiceBenchmark
