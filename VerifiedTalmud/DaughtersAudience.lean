import VerifiedTalmud.Catalog

namespace Talmud.DaughtersAudience
open Catalog

/- SOURCE: Bava Batra 119b:5–7.
MODELING: Compare only three stations of the transposed reading with Abba Hanan’s report of one joint appearance. Use ordered encounter slots. -/

def serial (assembly : Nat) (eleazar : Nat) (mosesTime : Nat) := assembly<eleazar ∧ eleazar<mosesTime

def together (p : Person) (assembly : Nat) (eleazar : Nat) (mosesTime : Nat) := p=«abba-hanan» ∧ assembly=eleazar ∧ eleazar=mosesTime

theorem shortInterval (assembly : Nat) (eleazar : Nat) (mosesTime : Nat) : mosesTime<assembly+2 → (serial assembly eleazar mosesTime ∨ together «abba-hanan» assembly eleazar mosesTime → mosesTime=assembly ∧ eleazar=assembly) := by
  unfold serial together at *
  grind

theorem unexplainedDelay (assembly : Nat) (eleazar : Nat) (mosesTime : Nat) : mosesTime=assembly+1 → ¬serial assembly eleazar mosesTime ∧ ¬together «abba-hanan» assembly eleazar mosesTime := by
  unfold serial together at *
  grind

end Talmud.DaughtersAudience
