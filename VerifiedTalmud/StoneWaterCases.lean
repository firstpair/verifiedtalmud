import VerifiedTalmud.Catalog
/-! 2:3:1–2. COMPARISON The cited teaching puts immersion of the vessel with its water on a festival and bringing the water into contact on Shabbat. -/
namespace Talmud.StoneWaterCases
open Catalog

inductive Case where | immerseFestival | contactStone | contactWood deriving DecidableEq
def allows (p : Option Person) (k : Case) := p = none ∧ k ≠ .contactWood

theorem split (k : Case) :
    (allows none k ∧ ¬allows (some «rabi») k) ↔ k = .immerseFestival ∨ k = .contactStone := by
  cases k <;> simp [allows]

theorem excluded (k : Case) :
    (¬ allows none k ∧ ¬allows (some «rabi») k) ↔ k = .contactWood := by
  cases k <;> simp [allows]

end Talmud.StoneWaterCases
