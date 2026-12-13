import VerifiedTalmud.Catalog
/-! Temurah 23b:14–15. SOURCE: the objection based on Jehoiada's teaching
has two alternative speakers. MODEL: allocation of hides for surplus-funded
burnt offerings, keeping the objection distinct from its source. -/
namespace Talmud.PriestlyHides
open Catalog

def count (p : Person) (total n : Nat) :=
  (p = «rabbi-yehudah-b-ilai» ∧ n = 0) ∨ (p = «yehoyada» ∧ n = total)
def objection (p : Person) := p = «rabbi-nehemiyah» ∨ p = «shimon-bar-yochai»

theorem first (t n : Nat) : count «rabbi-yehudah-b-ilai» t n ↔ n = 0 := by
  have h : «rabbi-yehudah-b-ilai» ≠ «yehoyada» := by decide
  simp [count,h]

theorem second (t n : Nat) : count «yehoyada» t n ↔ n = t := by
  have h : «yehoyada» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [count,h]

theorem common (t : Nat) : (∃ n, count «rabbi-yehudah-b-ilai» t n ∧ count «yehoyada» t n) ↔ t = 0 := by
  simp [first,second,eq_comm]

theorem alternatives : objection «rabbi-nehemiyah» ∧ objection «shimon-bar-yochai» ∧ «rabbi-nehemiyah» ≠ «shimon-bar-yochai» := by
  unfold objection
  decide

theorem conflict (t : Nat) (h : t > 0) :
    ¬∃ n, count «rabbi-yehudah-b-ilai» t n ∧ count «yehoyada» t n :=
  fun a => Nat.ne_of_gt h ((common _).mp a)

end Talmud.PriestlyHides
