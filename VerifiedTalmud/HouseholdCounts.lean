import VerifiedTalmud.Catalog

namespace Talmud.HouseholdCounts
open Catalog

/- SOURCE: Kiddushin 70b:11.
MODELING: Treat the two numbers reported through Rav Yehuda from Shmuel as variant counts, never additive. This does not endorse lineage claims or adjudicate the text. -/

def count (reporter subject : Person) (n : Nat) :=
  reporter = «shmuel-(amora)» ∧ subject = «pashhur-b-immer» ∧ (n = 400 ∨ n = 4000)

theorem identifiable (n : Nat) (h : count «shmuel-(amora)» «pashhur-b-immer» n) :
    (n > 400 ↔ n = 4000) ∧ (n < 4000 ↔ n = 400) := by
  simp [count] at h
  omega

theorem robust (limit : Nat) :
    (∀ n, count «shmuel-(amora)» «pashhur-b-immer» n → n ≤ limit) ↔
    4000 ≤ limit := by
  constructor
  · intro h
    exact h _ (by simp [count])
  · intro h n hn
    simp [count] at hn
    omega

theorem incompatible (x y : Nat) (hx : count «shmuel-(amora)» «pashhur-b-immer» x)
    (hy : count «shmuel-(amora)» «pashhur-b-immer» y) :
    ¬count «shmuel-(amora)» «pashhur-b-immer» (x+y) := by
  simp [count] at *
  omega

end Talmud.HouseholdCounts
