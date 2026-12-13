import VerifiedTalmud.Catalog

namespace Talmud.ConfessionReplacement
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 6:2:3.
MODELING: Count independent cases of omitted confession for the two examples. Compare only replacements caused by omission. The later questions of repeating a confession or lot remain open. -/

def replacements (p : Person) (one two : Nat) := if p=«rabbi-yehudah-b-ilai» then one+two else 0

theorem difference (a b : Nat) : replacements «rabbi-yehudah-b-ilai» a b-replacements «shimon-bar-yochai» a b=a+b := by
  have h : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [replacements,h]

theorem agree (a b : Nat) : replacements «rabbi-yehudah-b-ilai» a b=replacements «shimon-bar-yochai» a b ↔ a=0 ∧ b=0 := by
  have h : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [replacements,h]

end Talmud.ConfessionReplacement
