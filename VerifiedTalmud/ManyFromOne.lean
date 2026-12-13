import VerifiedTalmud.Catalog

namespace Talmud.ManyFromOne
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 1:8:8.
MODELING: Use Jonah’s reported objection as at least two rules from a single passage. Do not assign an exact count. -/

def challenge (p : Person) (passages : Nat) (rules : Nat) := p=«rabbi-yonah» ∧ passages=1 ∧ 2≤rules

theorem oneRuleBound (passages : Nat) (rules : Nat) : challenge «rabbi-yonah» passages rules → ¬rules≤passages := by
  unfold challenge at *
  grind

theorem necessaryCapacity (passages : Nat) (rules : Nat) (cap : Nat) : challenge «rabbi-yonah» passages rules → rules≤passages*cap → 2≤cap := by
  unfold challenge
  rintro ⟨_,hp,h⟩
  rw [hp, Nat.one_mul]
  omega

end Talmud.ManyFromOne
