import VerifiedTalmud.Catalog
/-! 23a:2. VARIANT In the lenient report, all three textual configurations support inference. Disagreement concerns rebuttal. -/
namespace Talmud.FreeTermAnalogy
open Catalog

inductive Free where | neither | one | both deriving DecidableEq
def rebut (p : Option Person) (f : Free) := f = .neither ∨ (p = none ∧ f = .one)

theorem split (f : Free) :
    (rebut none f ∧ ¬rebut (some «rabbi-yishmael-b-elisha») f) ↔ f = .one := by
  cases f <;> simp [rebut]

theorem finality (f : Free) :
    (¬rebut none f ∧ ¬rebut (some «rabbi-yishmael-b-elisha») f) ↔ f = .both := by
  cases f <;> simp [rebut]

end Talmud.FreeTermAnalogy
