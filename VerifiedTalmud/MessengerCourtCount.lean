import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MessengerCourtCount
open Catalog
set_option autoImplicit false

def enough (n : Nat) (j : Prop) := (n≥3 ∨ (j ∧ n≥2))

def attribution11 : List String := ["ועוד", "הא", "רבה", "אית", "ליה", "דרבא"]

def participant (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((attribution11.drop 2).take 1 = ["רבה"]) else
  if p = «rava» then decide ((attribution11.drop 5).take 1 = ["דרבא"]) else
  false

theorem gap (n : Nat) : (participant «rabbah-b-nachmani» = true ∧
     participant «rava» = true) ∧
    ((enough n True ∧ ¬enough n False) ↔ n=2) := by
  refine ⟨by decide, ?_⟩
  unfold enough at *
  grind

theorem robust (n : Nat) (j : Prop) (k : enough n j) : (participant «rabbah-b-nachmani» = true ∧
     participant «rava» = true) ∧
    (n≥2 ∧ enough (n+1) False) := by
  refine ⟨by decide, ?_⟩
  unfold enough at *
  grind

end Talmud.MessengerCourtCount
