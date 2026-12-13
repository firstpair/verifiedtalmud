import VerifiedTalmud.Catalog

namespace Talmud.IncenseFunding
open Catalog
set_option autoImplicit false

/-! DISPUTE profane compounding with proper treasury funding held fixed.
The later alignment in Hebrew is used where the English differs. -/
def clears (p : Person) (sacred : Prop) :=
  p = «rabbi-yehoshua-b-levi» ∨ p = «rabbi-yose-b-chanina» ∧ sacred
def parallel (p q : Person) :=
  (p = «rabbi-yose-b-chanina» ∧ q = «shmuel-(amora)») ∨
  (p = «rabbi-yehoshua-b-levi» ∧ q = «rabbi-yochanan-b-napacha»)

theorem difference (s : Prop) :
    (clears «rabbi-yehoshua-b-levi» s ∧ ¬clears «rabbi-yose-b-chanina» s) ↔ ¬s := by
  simp [clears,show «rabbi-yose-b-chanina» ≠ «rabbi-yehoshua-b-levi» by decide]

theorem identify (p q : Person) (h : parallel p q) :
    clears p False ↔ q = «rabbi-yochanan-b-napacha» := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [clears] <;> decide

theorem competing_alignment (p : Person) (h : parallel p «shmuel-(amora)») :
    p ≠ «rabbi-yehoshua-b-levi» := by
  have : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  have : «rabbi-yose-b-chanina» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold parallel at h
  grind

end Talmud.IncenseFunding
