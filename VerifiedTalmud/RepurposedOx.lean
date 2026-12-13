import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 93b:2-3. Rabba distinguishes continued plowing from a changed use. The opposing view retains equal shares.
MODEL: Use the hundred and two hundred example with profit in six equal units per block. Measure the smaller investor’s share.
-/
namespace Talmud.RepurposedOx
open Catalog

def test (v : Person) (changed : Bool) (blocks : Nat) := if v=«rabbah-b-nachmani» ∧ changed=true then 2*blocks else 3*blocks

theorem difference (c : Bool) (b : Nat) :
    test «rabbah-b-nachmani» c b<3*b ↔ c=true ∧ 0<b := by
  simp [test] at * <;> grind

theorem aggregate (a b : Nat) :
    3*(a+b)-(test «rabbah-b-nachmani» false a+test «rabbah-b-nachmani» true b)=b := by
  simp [test] at * <;> omega

end Talmud.RepurposedOx
