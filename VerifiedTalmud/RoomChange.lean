import VerifiedTalmud.Catalog

namespace Talmud.RoomChange
open Catalog
set_option autoImplicit false

/- House labels for successive locations. Count triggers, assuming the
    original conditions are re-established at each leg. -/
def trigger (authority : Person) (a b : Nat) :=
  authority = «rav-huna» ∧ a ≠ b

def count (p : Person) (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => (if p = «rav-huna» ∧ a ≠ b then 1 else 0) + count p b bs

theorem unchanged (a : Nat) (xs : List Nat) :
    count «rav-huna» a xs = 0 ↔ ∀ b ∈ xs, b = a := by
  induction xs generalizing a with
  | nil => simp [count]
  | cons b bs ih =>
    by_cases h : a = b
    · subst b
      simp [count,ih]
    · simp [count,ih,h,Ne.symm h]

theorem endpoint (a b c : Nat) (h : trigger «rav-huna» a c) :
    trigger «rav-huna» a b ∨ trigger «rav-huna» b c := by
  by_cases e : a = b
  · subst b
    exact .inr h
  · exact .inl ⟨rfl,e⟩

theorem return_trip (a b : Nat) (h : a ≠ b) :
    ¬trigger «rav-huna» a a ∧ count «rav-huna» a [b,a] = 2 := by
  simp [trigger,count,h,Ne.symm h]

end Talmud.RoomChange
