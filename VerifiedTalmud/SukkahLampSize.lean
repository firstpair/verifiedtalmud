import VerifiedTalmud.Catalog
/-! 29a:2. Compare the two accounts of the lamp with Rava’s other household items. -/
namespace Talmud.SukkahLampSize
open Catalog

inductive Item where | cups | dishes | jug | basket | lamp deriving DecidableEq
def inside (p : Person) (large : Bool) (i : Item) :=
  p = «rava» ∧ (i = .cups ∨ i = .lamp ∧ large = true)
theorem onlyLamp (i : Item) : (inside «rava» true i ∧ ¬ inside «rava» false i) ↔ i = .lamp := by
  cases i <;> simp [inside]
theorem onlyCups (i : Item) : (∀ b, inside «rava» b i) ↔ i = .cups := by
  cases i <;> simp [inside]
theorem outside (i : Item) : (∀ b, ¬ inside «rava» b i) ↔ i = .dishes ∨ i = .jug ∨ i = .basket := by
  cases i <;> simp [inside]

end Talmud.SukkahLampSize
