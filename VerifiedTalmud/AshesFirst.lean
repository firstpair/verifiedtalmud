import VerifiedTalmud.Catalog
/-! 12b:5–9. ORDER Compare the rule disallowing dry material first with Shimon’s reading of the two clauses. -/
namespace Talmud.AshesFirst
open Catalog

def valid (p : Person) (dryFirst : Bool) := dryFirst = false ∨ p = «shimon-bar-yochai»

theorem disputed (p : Person) (h : p ≠ «shimon-bar-yochai») (d : Bool) :
    (valid «shimon-bar-yochai» d ∧ ¬valid p d) ↔ d = true := by cases d <;> simp [valid,h]

theorem reversible (p : Person) (d : Bool) : (valid p d ∧ valid p (!d)) ↔ p = «shimon-bar-yochai» := by
  cases d <;> simp [valid]

end Talmud.AshesFirst
