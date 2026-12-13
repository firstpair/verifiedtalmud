import VerifiedTalmud.Catalog

namespace Talmud.FastSubstitutions
open Catalog

/- SOURCE: Taanit 15a:7–8.
MODELING: Judah replaces the two specified readings. Hold the eighteen ordinary and four remaining supplementary slots fixed. Count replacements to distinguish substitution from deletion. English paragraphs six and seven follow a chapter closing. -/

def total (p : Person) (replacements : Nat) := if p=«rabbi-yehudah-b-ilai» then 18+4+replacements else 24

theorem unique (n : Nat) : total «rabbi-yehudah-b-ilai» n=24 ↔ n=2 := by
  simp [total]; omega

theorem short (n : Nat) : 24-total «rabbi-yehudah-b-ilai» n=2-n := by
  simp [total]; omega

end Talmud.FastSubstitutions
