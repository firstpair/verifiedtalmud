import VerifiedTalmud.Catalog

namespace Talmud.HarvestAndYearTrust
open Catalog

/- SOURCE: Jerusalem Talmud Peah 8:2:1.
MODELING: Compare seasonal gifts, the poor tithe for its year and the Levite's unbounded period, retaining the stated customary-practice limitation in each. -/

def seasonal (season : Prop) (customary : Prop) := season ∧ customary

def annual (inYear : Prop) (customary : Prop) := inYear ∧ customary

def permanent (customary : Prop) := customary

theorem threeNestedScopes (season : Prop) (inYear : Prop) (customary : Prop) : (season → inYear) → (seasonal season customary → annual inYear customary) ∧ (annual inYear customary → permanent customary) := by
  unfold seasonal annual permanent at *
  grind

theorem middleOnly (season : Prop) (inYear : Prop) (customary : Prop) : annual inYear customary ∧ ¬seasonal season customary ∧ permanent customary ↔ customary ∧ inYear ∧ ¬season := by
  unfold seasonal annual permanent at *
  grind

end Talmud.HarvestAndYearTrust
