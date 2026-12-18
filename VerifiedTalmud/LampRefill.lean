import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LampRefill
open Catalog
set_option autoImplicit false

def refill (p : Person) (o l n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (l≤o ∧ n=o)

def attribution9 : List String := ["איתמר", "נמי", "אמר", "רבי", "אבהו", "אמר", "ר'", "יוחנן", "ואמרי", "לה", "אמר", "רבי", "אבא", "אמר", "רבי", "חנינא", "אמר", "רבי", "נר", "שכבתה", "נידשן", "השמן", "נידשנה", "הפתילה", "כיצד", "עושה", "מטיבה", "ונותן", "בה", "שמן", "כמדה", "ראשונה", "ומדליקה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution9.drop 3).take 2 = ["רבי", "אבהו"]) else
  if p = «rabbi-abba» then decide ((attribution9.drop 11).take 2 = ["רבי", "אבא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution9.drop 14).take 2 = ["רבי", "חנינא"]) else
  if p = «rabi» then decide ((attribution9.drop 16).take 3 = ["אמר", "רבי", "נר"]) else
  false

theorem difference (o l n : Nat) (h : refill «rabbi-yochanan-b-napacha» o l n) : (participant «rabbi-abahu» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabi» = true) ∧
    (n-(o-l)=l ∧ (n=o-l ↔ l=0)) := by
  refine ⟨by decide, ?_⟩
  unfold refill at *
  grind

theorem total (o l n : Nat) (h : refill «rabbi-yochanan-b-napacha» o l n) : (participant «rabbi-abahu» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabi» = true) ∧
    ((o+n=2*o) ∧ (o-l)+n+l=2*o) := by
  refine ⟨by decide, ?_⟩
  unfold refill at *
  grind

end Talmud.LampRefill
