import VerifiedTalmud.Catalog
/-! Jerusalem Ketubot 1:2:1–4. Compare Shmuel’s sacred standard
and Rabbi Yehoshua ben Levi’s current coin. Both rates are parameters.
Use 200 and 100 units for the two amounts, without asserting an exchange rate. -/
namespace Talmud.CoinStandard
open Catalog

def payment (p : Person) (sacred current amount : Nat) :=
  (p = «shmuel-(amora)» ∧ amount = 200*sacred) ∨ (p = «rabbi-yehoshua-b-levi» ∧ amount = 200*current)
def widow (p : Person) (s c x : Nat) := payment p s c (2*x)
theorem proportional (p : Person) (s c a b : Nat)
    (x : payment p s c a) (y : widow p s c b) : a = 2*b := by
  have : «shmuel-(amora)» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold widow at y
  unfold payment at *
  grind
theorem standard (s c b : Nat) : widow «shmuel-(amora)» s c b ↔ b = 100*s := by
  simp [widow,payment,show «shmuel-(amora)» ≠ «rabbi-yehoshua-b-levi» by decide]
  omega
theorem difference (s c x y : Nat) (a : widow «shmuel-(amora)» s c x) (b : widow «rabbi-yehoshua-b-levi» s c y) :
    x = y ↔ s = c := by
  rw [standard] at a
  simp [widow,payment,show «rabbi-yehoshua-b-levi» ≠ «shmuel-(amora)» by decide] at b
  omega
theorem shared (s c : Nat) : (∃ x, payment «shmuel-(amora)» s c x ∧ payment «rabbi-yehoshua-b-levi» s c x) ↔ s=c := by
  simp [payment,show «rabbi-yehoshua-b-levi» ≠ «shmuel-(amora)» by decide,show «shmuel-(amora)» ≠ «rabbi-yehoshua-b-levi» by decide]
  omega

end Talmud.CoinStandard
