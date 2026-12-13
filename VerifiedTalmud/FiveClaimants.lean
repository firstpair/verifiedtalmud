import VerifiedTalmud.Catalog

namespace Talmud.FiveClaimants
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 15:9:1–2.
MODELING: Use equal positive ketubah amounts and five claimants. Apply the distinction between document and money in Abun’s bracketed qualification as a conditional reading. Count monetary provision only, independently of the five documents of release. -/

def required (p : Person) (money : Bool) (amount : Nat) :=
  if p = Person.akiva ∨ money = true then 5*amount else amount

theorem diff (m : Bool) (a : Nat) :
    required Person.akiva m a - required «rabbi-tarfon» m a =
      if m then 0 else 4*a := by
  have ne : «rabbi-tarfon» ≠ Person.akiva := by decide
  cases m <;> simp [required,ne] <;> omega

theorem budget (m : Bool) (a funds : Nat) :
    (required «rabbi-tarfon» m a ≤ funds ∧ funds < required Person.akiva m a)
      ↔ m = false ∧ a ≤ funds ∧ funds < 5*a := by
  have ne : «rabbi-tarfon» ≠ Person.akiva := by decide
  cases m <;> simp [required,ne] <;> omega

theorem oneShare (m : Bool) (a : Nat) (h : 0 < a) :
    required «rabbi-tarfon» m a = required Person.akiva m a ↔ m = true := by
  have ne : «rabbi-tarfon» ≠ Person.akiva := by decide
  cases m <;> simp [required,ne] <;> omega

theorem uniform (a funds : Nat) :
    (∀ m, required «rabbi-tarfon» m a ≤ funds ∧ required Person.akiva m a ≤ funds)
      ↔ a ≤ funds/5 := by
  constructor
  · intro h
    have k := (h true).2
    simp [required] at k
    omega
  · intro h m
    unfold required
    grind

end Talmud.FiveClaimants
