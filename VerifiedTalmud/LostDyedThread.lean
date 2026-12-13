import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Orlah 3:2:1–2. DISPUTE Unlocatable thread of one sit. MODELING One dyed unit with the rest ordinary, using the Hebrew count of one in 201. No inference about identifiable threads. -/
namespace Talmud.LostDyedThread
open Catalog

def burn (p : Person) (ordinary : Nat) := p = «rabbi-meir» ∧ 0 < ordinary
def canCancel (ordinary : Nat) := 201 ≤ 1 + ordinary
theorem split (n : Nat) : burn «rabbi-meir» n ∧ canCancel n ↔ 200 ≤ n := by
  simp only [burn,canCancel,true_and]
  omega
theorem edge (n : Nat) : burn «rabbi-meir» n ∧ ¬canCancel n ∧ canCancel (n+1) ↔ n = 199 := by
  simp only [burn,canCancel,true_and]
  omega
theorem persistent (m n : Nat) (h : burn «rabbi-meir» m ∧ canCancel m) (le : m ≤ n) :
    burn «rabbi-meir» n ∧ canCancel n := (split n).mpr (Nat.le_trans ((split m).mp h) le)

end Talmud.LostDyedThread
