import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OgDoorSelection
open Catalog

/- SOURCE: Eruvin 30a:5–6.
MODELING: Compare Johanan's four-handbreadth opening with the explanation that the unique large opening will be widened for Og. Take every other width below four and actual passage to require more than four. -/

def door (p : Person) (ordinary : Nat) (chosen : Nat) := p=«rabbi-yochanan-b-napacha» ∧ ordinary<4 ∧ chosen=4

def passage (p : Person) (chosen : Nat) (required : Nat) := p=«og» ∧ chosen<required

def attribution5 : List String := ["איבעיא", "להו", "פליגי", "רבנן", "עליה", "דרבי", "שמעון", "בן", "אלעזר", "או", "לא", "ת\"ש", "דאמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "עוג", "מלך", "הבשן", "פיתחו", "בארבעה"]

def participant (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((attribution5.drop 13).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((attribution5.drop 5).take 4 = ["דרבי", "שמעון", "בן", "אלעזר"]) else
  false

theorem wideningEconomy (ordinary : Nat) (chosen : Nat) (required : Nat) : (participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-shimon-b-elazar» = true) ∧
    (door «rabbi-yochanan-b-napacha» ordinary chosen → passage «og» chosen required → required-chosen<required-ordinary) := by
  refine ⟨by decide, ?_⟩
  unfold door passage at *
  grind

theorem noFixedFit (ordinary : Nat) (chosen : Nat) (required : Nat) : (participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-shimon-b-elazar» = true) ∧
    (door «rabbi-yochanan-b-napacha» ordinary chosen → passage «og» chosen required → ∀ n, (4≤chosen+n ∧ chosen+n<required) ↔ n<required-4) := by
  refine ⟨by decide, ?_⟩
  unfold door passage at *
  grind

end Talmud.OgDoorSelection
