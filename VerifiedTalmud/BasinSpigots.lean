import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BasinSpigots
open Catalog
set_option autoImplicit false

def capacity (p : Person) (n r : Nat) := p=«ben-qatin» ∧ n≤12*r

def attribution6 : List String := ["ת\"ש", "בן", "קטין", "עשה", "שנים", "עשר", "דד", "לכיור", "אף", "הוא", "עשה", "מוכני", "לכיור", "שלא", "יהיו", "מימיו", "נפסלין", "בלינה", "מאי", "לאו", "רבי", "אלעזר", "ברבי", "שמעון", "היא", "לא", "רבי", "היא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((attribution6.drop 20).take 4 = ["רבי", "אלעזר", "ברבי", "שמעון"]) else
  if p = «rabi» then decide ((attribution6.drop 25).take 3 = ["לא", "רבי", "היא"]) else
  false

theorem last (n r : Nat) : (participant «rabbi-elazar-b-shimon» = true ∧
     participant «rabi» = true) ∧
    ((capacity «ben-qatin» n (r+1) ∧ ¬capacity «ben-qatin» n r) ↔ 12*r<n ∧ n≤12*r+12) := by
  refine ⟨by decide, ?_⟩
  unfold capacity at *
  grind

theorem unused (n r : Nat) (x : capacity «ben-qatin» n (r+1)) (k : ¬capacity «ben-qatin» n r) : (participant «rabbi-elazar-b-shimon» = true ∧
     participant «rabi» = true) ∧
    (12*(r+1)-n<12 ∧ (12*(r+1)-n=0 ↔ n=12*r+12)) := by
  refine ⟨by decide, ?_⟩
  unfold capacity at *
  grind

end Talmud.BasinSpigots
