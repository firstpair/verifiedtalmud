import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FinalLeaven
open Catalog
set_option autoImplicit false

def leaven (p : Person) (l : Prop) (a b s : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (a<s ∧ b<s ∧ s≤a+b ∧ l)

def attribution12 : List String := ["ואין", "המחומץ", "מחמץ", "כו'", "אמר", "רבי", "אבא", "אמר", "רבי", "יוחנן", "מתניתין", "דלא", "כרבי", "אליעזר"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution12.drop 4).take 4 = ["אמר", "רבי", "אבא", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution12.drop 7).take 4 = ["אמר", "רבי", "יוחנן", "מתניתין"]) else
  false

theorem order (a b s : Nat) (x : leaven «rabbi-eliezer-b-hyrcanus» True a b s) : (participant «rabbi-abba» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬ leaven «rabbi-eliezer-b-hyrcanus» False a b s ∧ 0<a ∧ 0<b) := by
  refine ⟨by decide, ?_⟩
  unfold leaven at *
  grind

theorem minimum (a b s : Nat) (x : leaven «rabbi-eliezer-b-hyrcanus» True a b s) : (participant «rabbi-abba» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (s-b≤a ∧ s-a≤b ∧ ¬(s≤a)) := by
  refine ⟨by decide, ?_⟩
  unfold leaven at *
  grind

end Talmud.FinalLeaven
