import VerifiedTalmud.Catalog
/-! 18b:3–4. Compare the range permitted within a portico in a field in whole cubits. Do not extend the result to a sukkah. -/
namespace Talmud.PorticoCarrying
open Catalog

def reach (p : Person) (width : Nat) := if p = «rav» then width else min width 4
theorem small (w : Nat) : reach «rav» w = reach «shmuel-(amora)» w ↔ w ≤ 4 := by
  have h : «shmuel-(amora)» ≠ «rav» := by decide
  simp [reach,h]; omega
theorem distance (d w : Nat) :
    (d ≤ reach «rav» w ∧ reach «shmuel-(amora)» w < d) ↔ 4 < d ∧ d ≤ w := by
  have h : «shmuel-(amora)» ≠ «rav» := by decide
  simp [reach,h]; omega
theorem gap (w : Nat) : reach «rav» w - reach «shmuel-(amora)» w = w - 4 := by
  have h : «shmuel-(amora)» ≠ «rav» := by decide
  simp [reach,h]; omega

end Talmud.PorticoCarrying
