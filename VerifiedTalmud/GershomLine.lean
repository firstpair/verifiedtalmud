import VerifiedTalmud.Catalog
/-! Bava Batra 109b:8–9. Restrict descent to the two links discussed.
The cited Manasseh label is kept as a textual association only. -/
namespace Talmud.GershomLine
open Catalog

def father (p c : Person) := (p = «moses» ∧ c = «gershom») ∨ (p = «gershom» ∧ c = «yehonatan-ben-gershom»)
def grandfather (p c : Person) := ∃ x, father p x ∧ father x c
def attached (p c : Person) := grandfather p c ∨ (p = «manasseh-(grandfather-of-yonatan-ben-gershom)» ∧ c = «yehonatan-ben-gershom»)
theorem chain (p : Person) : grandfather p «yehonatan-ben-gershom» ↔ p = «moses» := by
  simp [grandfather, father, show «yehonatan-ben-gershom» ≠ «gershom» by decide, show «gershom» ≠ «yehonatan-ben-gershom» by decide]
theorem middle (x : Person) : father «moses» x ∧ father x «yehonatan-ben-gershom» ↔ x = «gershom» := by
  simp [father, show «yehonatan-ben-gershom» ≠ «gershom» by decide, show «moses» ≠ «gershom» by decide]
theorem extra (p : Person) : attached p «yehonatan-ben-gershom» ∧ ¬ grandfather p «yehonatan-ben-gershom» ↔ p = «manasseh-(grandfather-of-yonatan-ben-gershom)» := by
  simp only [attached,chain]
  have : «manasseh-(grandfather-of-yonatan-ben-gershom)» ≠ «moses» := by decide
  grind
theorem noCollapse : ¬∀ p, attached p «yehonatan-ben-gershom» → grandfather p «yehonatan-ben-gershom» := by
  intro h
  exact (extra «manasseh-(grandfather-of-yonatan-ben-gershom)» |>.mpr rfl).2 (h _ (extra «manasseh-(grandfather-of-yonatan-ben-gershom)» |>.mpr rfl).1)

end Talmud.GershomLine
