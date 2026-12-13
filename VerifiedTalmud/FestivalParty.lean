import VerifiedTalmud.Catalog

namespace Talmud.FestivalParty
open Catalog
set_option autoImplicit false

def passes (p : Person) (count : Nat) (capable : Prop) :=
  capable ∧ (2 ≤ count ∨ (p = «rabbi-yose-b-chalafta» ∧ count = 1))

theorem difference (n : Nat) (c : Prop) :
    passes «rabbi-yose-b-chalafta» n c ∧ ¬passes «rabbi-yehudah-b-ilai» n c ↔ n = 1 ∧ c := by
  have d : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold passes
  grind

theorem incapable (p : Person) (n : Nat) (h : 2 ≤ n) :
    (¬passes p n False ∧ passes p n True) ∧ ¬passes p (n+100) False := by
  unfold passes at *
  grind

end Talmud.FestivalParty
