import VerifiedTalmud.Catalog

namespace Talmud.JoinedPorch
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 8:9:3.
MODELING: The person identifies the target of each objection. Interpret the replies as requiring a common level for aggregation. Use contiguous strips in whole cubits to illustrate the four-cubit test. Equal contributions in different examples need not be the same physical spaces. -/

def joined (target : Person) (level : Prop) (a b c : Nat) :=
  level ∧ ((target=«rabbi-yochanan-b-napacha» ∧ 4≤a+b) ∨
           (target=«rabbi-shimon-b-lakish» ∧ 4≤a+b+c))

theorem extra (a b c : Nat) (l : Prop) :
    (joined «rabbi-shimon-b-lakish» l a b c ∧ ¬joined «rabbi-yochanan-b-napacha» l a b c)
    ↔ l ∧ a+b<4 ∧ 4-(a+b)≤c := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  simp [joined,ne,Ne.symm ne]
  grind

theorem unavoidable (a b : Nat) :
    (∀ c, joined «rabbi-shimon-b-lakish» True a b c) ↔ joined «rabbi-yochanan-b-napacha» True a b 0 := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  simp [joined,ne,Ne.symm ne]
  constructor
  · intro h
    specialize h 0
    omega
  · intro h c
    omega

end Talmud.JoinedPorch
