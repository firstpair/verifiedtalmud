import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TwitchingState
open Catalog
set_option autoImplicit false

def separated (p : Person) (t d v : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (t<d ∧ t≤v)

def attribution6 : List String := ["גופא", "שחט", "בה", "שנים", "או", "רוב", "שנים", "ועדיין", "היא", "מפרכסת", "חזקיה", "אמר", "אינה", "לאברים", "ר'", "יוחנן", "אמר", "ישנה", "לאברים", "אמר", "ר'", "אלעזר", "נקוט", "להא", "דר'", "יוחנן", "בידך", "דתני", "רב", "אושעיא", "כוותיה"]

def participant (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((attribution6.drop 10).take 1 = ["חזקיה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution6.drop 21).take 1 = ["אלעזר"]) else
  if p = «rav-hoshaya» then decide ((attribution6.drop 28).take 2 = ["רב", "אושעיא"]) else
  false

theorem persists (t d v : Nat) (x : separated «rabbi-yochanan-b-napacha» t d v) (y : d≤v) : (participant «hizkiyah-b-hiyya» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rav-hoshaya» = true) ∧
    (separated «rabbi-yochanan-b-napacha» t d (v+1) ∧ t<v) := by
  refine ⟨by decide, ?_⟩
  unfold separated at *
  grind

theorem boundary (t d v : Nat) (x : separated «rabbi-yochanan-b-napacha» t d v) (y : d≤v) : (participant «hizkiyah-b-hiyya» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rav-hoshaya» = true) ∧
    (¬separated «rabbi-yochanan-b-napacha» (t+1) d v ↔ t+1=d) := by
  refine ⟨by decide, ?_⟩
  unfold separated at *
  grind

end Talmud.TwitchingState
