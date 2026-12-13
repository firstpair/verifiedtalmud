import VerifiedTalmud.Catalog

namespace Talmud.HourConfusion
open Catalog
set_option autoImplicit false

/-! Two comparisons of the fifth and seventh hours. -/
inductive Account where | observers | endpoints
def speaker : Account → Option Person
  | .observers => none -- the first Yose has no patronymic here
  | .endpoints => some «rebbi-yose-b-rebbu-abun»

def confused (a : Account) (careful outer : Prop) :=
  match a with
  | .observers => ¬ careful
  | .endpoints => ¬ outer

theorem separates (c o : Prop) :
    (confused .observers c o ↔ confused .endpoints c o) ↔ (c ↔ o) := by
  simp [confused]
  <;> grind

theorem diagnosis (a : Account) :
    confused a True False ↔ speaker a = some «rebbi-yose-b-rebbu-abun» := by
  cases a <;> simp [confused,speaker] <;> decide

theorem same_cases (a : Account) :
    ¬confused a True True ∧ confused a False False := by
  cases a <;> simp [confused]

def fits (unit radius : Nat) := 7*unit - 4*unit > radius ∧ 6*unit - 5*unit ≤ radius

theorem radius_range (u r : Nat) : fits u r ↔ u ≤ r ∧ r < 3*u := by
  unfold fits
  omega

theorem nonempty (u : Nat) : (∃ r, fits u r) ↔ 0 < u := by
  simp only [radius_range]
  constructor
  · rintro ⟨r,h,k⟩
    omega
  · intro h
    exact ⟨u,by omega⟩

end Talmud.HourConfusion
