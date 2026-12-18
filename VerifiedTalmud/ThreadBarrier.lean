import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ThreadBarrier
open Catalog
set_option autoImplicit false

def interpose (p : Person) (v : Prop) (w h : Nat) := p=«rav-chisda» ∧ 0<w ∧ 0<h ∧ (v ∨ 3≤w ∧ 3≤h)

def attribution6 : List String := ["ופליגא", "דרבא", "דאמר", "רבא", "אמר", "רב", "חסדא", "במקום", "בגדים", "אפי'", "נימא", "אחת", "חוצצת", "שלא", "במקום", "בגדים", "שלש", "על", "שלש", "חוצצות", "פחות", "מכאן", "אינן", "חוצצות"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution6.drop 2).take 3 = ["דאמר", "רבא", "אמר"]) else
  false

theorem distinguish (w h : Nat) : (participant «rava» = true) ∧
    (interpose «rav-chisda» True w h ∧ ¬interpose «rav-chisda» False w h ↔ 0<w ∧ 0<h ∧ (w<3 ∨ h<3)) := by
  refine ⟨by decide, ?_⟩
  unfold interpose at *
  grind

theorem grow (w h k : Nat) : (participant «rava» = true) ∧
    (interpose «rav-chisda» False (w+k) (h+k) ↔ 3-w≤k ∧ 3-h≤k) := by
  refine ⟨by decide, ?_⟩
  unfold interpose at *
  grind

end Talmud.ThreadBarrier
