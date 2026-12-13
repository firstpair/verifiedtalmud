import VerifiedTalmud.Catalog
/-! 78b:15–16. DISPUTE Zeira locates agreement in the two explicit declarations. -/
namespace Talmud.SurplusLoaves
open Catalog

inductive Intent where | forty | allOrNone | silent deriving DecidableEq
def selected (p : Person) (i : Intent) : Nat :=
  match i with
  | .forty => 40
  | .allOrNone => 0
  | .silent => if p = «rabbi-yochanan-b-napacha» then 0 else 40

theorem boundary (other : Person) (h : other ≠ «rabbi-yochanan-b-napacha») (i : Intent) :
    selected «rabbi-yochanan-b-napacha» i ≠ selected other i ↔ i = .silent := by
  cases i <;> simp [selected,h]

theorem sameOutcome (i : Intent) :
    selected «rabbi-yochanan-b-napacha» i = selected «rabbi-yochanan-b-napacha» .allOrNone ↔ i ≠ .forty := by
  cases i <;> decide

end Talmud.SurplusLoaves
