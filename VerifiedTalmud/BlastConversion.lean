import VerifiedTalmud.Catalog

namespace Talmud.BlastConversion
open Catalog

/- SOURCE: Arakhin 10a:2–6.
MODELING: Count complete three-sound sequences. Translate between numerical bounds, without asserting every intermediate number occurs. -/

def groups (p : Person) (series : Nat) := p=«rabbi-yehudah-b-ilai» ∧ 7≤series ∧ series≤16

def sounds (count : Nat) := 21≤count ∧ count≤48

theorem exactConversion (series : Nat) : groups «rabbi-yehudah-b-ilai» series ↔ sounds (3*series) := by
  unfold groups sounds at *
  grind

theorem incompleteTriples  : sounds 22 ∧ ¬∃ n : Nat, groups «rabbi-yehudah-b-ilai» n ∧ 3*n=22 := by
  unfold groups sounds at *
  grind

end Talmud.BlastConversion
