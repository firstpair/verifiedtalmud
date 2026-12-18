import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.JourneyInterval
open Catalog
set_option autoImplicit false

def relies (p : Person) (e d t : Nat) := p=«rabbi-shimon-b-lakish» ∧ (e+d<t)

def attribution18 : List String := ["אמר", "ריש", "לקיש", "משום", "רבי", "יהודה", "נשיאה", "והוא", "שבא", "ומצאה", "בתוך", "ימי", "עונתה"]

def participant (p : Person) : Bool :=
  if p = «yehuda-nesia-journey» then decide ((attribution18.drop 4).take 3 = ["רבי", "יהודה", "נשיאה"]) else
  false

theorem remaining (e d t : Nat) (x : e<t) : (participant «yehuda-nesia-journey» = true) ∧
    (relies «rabbi-shimon-b-lakish» e d t ↔ d<t-e) := by
  refine ⟨by decide, ?_⟩
  unfold relies at *
  grind

theorem shift (e d t k : Nat) (h : k≤d) : (participant «yehuda-nesia-journey» = true) ∧
    (relies «rabbi-shimon-b-lakish» (e+k) (d-k) t ↔ relies «rabbi-shimon-b-lakish» e d t) := by
  refine ⟨by decide, ?_⟩
  unfold relies at *
  grind

end Talmud.JourneyInterval
