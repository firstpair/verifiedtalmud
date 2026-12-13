import VerifiedTalmud.Catalog
/-! 41a:6–9. DISPUTE Added liquids versus a pot roast cooked in its own juices. -/
namespace Talmud.CookingMedium
open Catalog

inductive Medium where | water | another | juices deriving DecidableEq
def forbidden (p : Option Person) (m : Medium) :=
  m ≠ .juices ∨ p = some «rabi»

theorem exclusive (m : Medium) :
    (forbidden (some «rabi») m ∧ ¬ forbidden none m) ↔ m = .juices := by
  simp [forbidden]

theorem added (m : Medium) :
    (forbidden none m ∧ forbidden (some «rabi») m) ↔ m = .water ∨ m = .another := by
  cases m <;> simp [forbidden]

end Talmud.CookingMedium
