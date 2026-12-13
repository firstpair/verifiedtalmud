import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 96a:7-9. The reply to Jeremiah moves from pedestrian to horses, short to long course and dry ground to marsh.
MODEL: Model the parable by three nondecreasing burden increments. Failure means burden exceeds a fixed capacity. No numerical equivalence to rewards is assumed.
-/
namespace Talmud.JeremiahRunnerAnalogy
open Catalog

def test (v : Person) (capacity base speed length terrain : Nat) := v=«jeremiah» ∧ capacity<base+speed+length+terrain

theorem criterion (c b h l t : Nat) (k : test «jeremiah» c b 0 0 0) :
    test «jeremiah» c b h l t ∧ test «jeremiah» c b h 0 0 ∧ test «jeremiah» c b 0 l 0 ∧ test «jeremiah» c b 0 0 t := by
  simp [test] at * <;> grind

theorem boundary (c b h l t : Nat) :
    test «jeremiah» c b h l t ∧ ¬test «jeremiah» c b 0 0 0 ↔ b≤c ∧ c-b<h+l+t := by
  simp [test] at * <;> grind

end Talmud.JeremiahRunnerAnalogy
