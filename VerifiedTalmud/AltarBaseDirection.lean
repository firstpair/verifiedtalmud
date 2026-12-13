import VerifiedTalmud.Catalog
/-! 53a:12–13. DISPUTE Compare the residual blood from inside and outside in the two uniform rulings. -/
namespace Talmud.AltarBaseDirection
open Catalog

inductive Side where | west | south deriving DecidableEq
def base (p : Person) (inside : Bool) : Side :=
  if p = «rabbi-yishmael-b-elisha» then .west else if p = «shimon-bar-yochai» then .south else if inside then .west else .south

theorem separate (a b : Bool) : base «rabbi-yishmael-b-elisha» a ≠ base «shimon-bar-yochai» b := by cases a <;> cases b <;> decide

theorem cannotRecover (a : Bool) :
    base «rabbi-yishmael-b-elisha» a = base «rabbi-yishmael-b-elisha» (!a) ∧ base «shimon-bar-yochai» a = base «shimon-bar-yochai» (!a) := by cases a <;> decide

end Talmud.AltarBaseDirection
