import VerifiedTalmud.Catalog

namespace Talmud.OpposedCompensationAnalogies
open Catalog

/- SOURCE: Bava Kamma 44b:4–6.
MODELING: Compare Yehuda's financial analogy with Shimon's alternative source for unintentional damages. Use binary source outcomes. -/

def firstRule (p : Person) (ransom : Prop) (liable : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (liable ↔ ransom)

def secondRule (p : Person) (other : Prop) (liable : Prop) := p=«shimon-bar-yochai» ∧ (liable ↔ other)

theorem conflictCriterion (ransom : Prop) (other : Prop) (liable : Prop) : firstRule «rabbi-yehudah-b-ilai» ransom liable → (secondRule «shimon-bar-yochai» other liable ↔ (ransom ↔ other)) := by
  unfold firstRule secondRule at *
  grind

theorem discriminatingVerdict (ransom : Prop) (other : Prop) (liable : Prop) : ransom → ¬other → (¬liable ↔ secondRule «shimon-bar-yochai» other liable ∧ ¬firstRule «rabbi-yehudah-b-ilai» ransom liable) := by
  unfold firstRule secondRule at *
  grind

end Talmud.OpposedCompensationAnalogies
