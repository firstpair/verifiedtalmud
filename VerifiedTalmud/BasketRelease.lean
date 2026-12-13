import VerifiedTalmud.Catalog
/-! 27a:1. INFERENCE Compare the earlier division of the basket with Akiva’s rule that partial release extends to the entire vow. -/
namespace Talmud.BasketRelease
open Catalog

inductive Fruit where | white | black | benotShuach deriving DecidableEq
def released (p : Option Person) (x : Fruit) := x = .benotShuach ∨ p = some «rabbi-akiva»

theorem added (x : Fruit) :
    (released (some «rabbi-akiva») x ∧ ¬ released none x) ↔ x = .white ∨ x = .black := by
  cases x <;> simp [released]

theorem uniform (x y : Fruit) :
    (released (some «rabbi-akiva») x ↔ released (some «rabbi-akiva») y) ∧
    ((released none x ↔ released none y) ↔ (x = .benotShuach ↔ y = .benotShuach)) := by
  simp [released]

end Talmud.BasketRelease
