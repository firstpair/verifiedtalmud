import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.JosephRelativeYears
open Catalog
set_option autoImplicit false

def precedes (p : Person) (j b : Nat) := p=«joseph» ∧ (j<b)

def attribution10 : List String := ["ואמר", "רב", "יהודה", "אמר", "רב", "ואיתימא", "רבי", "חמא", "ברבי", "חנינא", "מפני", "מה", "מת", "יוסף", "קודם", "לאחיו", "מפני", "שהנהיג", "עצמו", "ברבנות"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution10.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution10.drop 4).take 2 = ["רב", "ואיתימא"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((attribution10.drop 7).take 3 = ["חמא", "ברבי", "חנינא"]) else
  false

theorem earliest (j a b : Nat) (x : precedes «joseph» j a) (y : precedes «joseph» j b) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-hama-b-r-hanina» = true) ∧
    (precedes «joseph» j (min a b) ∧ max a b-j≥min a b-j) := by
  refine ⟨by decide, ?_⟩
  unfold precedes at *
  grind

theorem age_limit (j a b : Nat) (x : precedes «joseph» j b) (h : a≤j) (c : Nat) (k : c≤a) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-hama-b-r-hanina» = true) ∧
    (j-a<b-c ∧ b-c-(j-a)=b-j+(a-c)) := by
  refine ⟨by decide, ?_⟩
  unfold precedes at *
  grind

end Talmud.JosephRelativeYears
