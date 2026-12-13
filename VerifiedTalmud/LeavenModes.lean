import VerifiedTalmud.Catalog

namespace Talmud.LeavenModes
open Catalog
set_option autoImplicit false

def threshold (p : Person) (clear : Prop) (olive date n : Nat) :=
  olive ≤ n ∧ (p = «rabbi-yose-b-chanina» ∧ clear → date ≤ n)

theorem comparison (c : Prop) (o d n : Nat) :
    threshold «rabbi-yochanan-b-napacha» c o d n ∧ ¬threshold «rabbi-yose-b-chanina» c o d n ↔
    c ∧ o ≤ n ∧ n < d := by
  have h : «rabbi-yochanan-b-napacha» ≠ «rabbi-yose-b-chanina» := by decide
  unfold threshold
  grind

theorem possible (o d : Nat) :
    (∃ n, threshold «rabbi-yose-b-chanina» False o d n ∧
      ¬threshold «rabbi-yose-b-chanina» True o d n) ↔ o < d := by
  simp [threshold]
  constructor
  · rintro ⟨n,h,k⟩
    omega
  · intro h
    exact ⟨o,by omega,by omega⟩

end Talmud.LeavenModes
