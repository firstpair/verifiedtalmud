import VerifiedTalmud.Catalog

namespace Talmud.InterruptedAlone
open Catalog
set_option autoImplicit false

/- In private, consider a collection of otherwise identical instances. -/
def interruptions (p : Person) (water dry : Nat) :=
  if p = «rabbi-meir» then water+dry else if p = «rabbi-yehudah-b-ilai» then water else 0

theorem reconstruct (w d : Nat) :
    interruptions «rabbi-meir» w d - interruptions «rabbi-yehudah-b-ilai» w d = d ∧
    (interruptions «rabbi-meir» w d = interruptions «rabbi-yehudah-b-ilai» w d ↔ d = 0) := by
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  simp [interruptions,h]

theorem realizable (m j : Nat) :
    (∃ w d, interruptions «rabbi-meir» w d = m ∧ interruptions «rabbi-yehudah-b-ilai» w d = j)
    ↔ j ≤ m := by
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  constructor
  · rintro ⟨w,d,a,b⟩
    simp [interruptions,h] at a b
    omega
  · intro b
    exact ⟨j,m-j,by simp [interruptions,h]; omega⟩

end Talmud.InterruptedAlone
