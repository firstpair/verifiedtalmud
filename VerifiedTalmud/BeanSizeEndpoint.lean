import VerifiedTalmud.Catalog
/-! 58b:20. The textual unit is a split bean. Compare sizes in any common integral subdivision of the unit. -/
namespace Talmud.BeanSizeEndpoint
open Catalog

def words : List String := ["אמר", "רב", "הונא", "כגריס", "אינה", "תולה", "פחות", "מכגריס", "תולה", "ורב", "חסדא", "אמר", "כגריס", "תולה", "יתר", "מכגריס", "אינה", "תולה"]

def admit (p : Person) (size unit : Nat) := if p = «rav-huna» then size < unit else size ≤ unit
theorem endpoint (s n : Nat) : (admit «rav-chisda» s n ∧ ¬ admit «rav-huna» s n) ↔ s = n := by
  have h : «rav-chisda» ≠ «rav-huna» := by decide
  simp [admit,h]; omega
theorem common (s n : Nat) : (admit «rav-chisda» s n ↔ admit «rav-huna» s n) ↔ s ≠ n := by
  have h : «rav-chisda» ≠ «rav-huna» := by decide
  simp [admit,h]; omega
theorem text : words[3]? = words[12]? ∧ words[4]? = some "אינה" ∧
    words[13]? = some "תולה" ∧ (admit «rav-chisda» 1 1 ∧ ¬ admit «rav-huna» 1 1) := by
  rw [endpoint]; decide

end Talmud.BeanSizeEndpoint
