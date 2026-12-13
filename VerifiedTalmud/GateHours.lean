import VerifiedTalmud.Catalog
/-! Nazir 45a:12–14. SOURCE: R. Yitzhak excludes a separate transport
step. Abba Hanan reports the open entrance requirement in R. Eliezer's
name. MODEL: test the two necessary conditions independently. -/
namespace Talmud.GateHours
open Catalog

def passes (p : Person) (openGate transport : Bool) :=
  (p = «rabbi-yitzhak» ∧ transport = false) ∨ (p = «abba-hanan» ∧ openGate = true)

theorem timing (a b : Bool) : passes «abba-hanan» a b ↔ a = true := by
  have h : «abba-hanan» ≠ «rabbi-yitzhak» := by decide
  simp [passes,h]

theorem placement (a b : Bool) : passes «rabbi-yitzhak» a b ↔ b = false := by
  have h : «rabbi-yitzhak» ≠ «abba-hanan» := by decide
  simp [passes,h]

theorem both (a b : Bool) : (passes «abba-hanan» a b ∧ passes «rabbi-yitzhak» a b) ↔
    (a,b) = (true,false) := by simp [timing,placement]

theorem split : (passes «abba-hanan» true true ∧ ¬passes «rabbi-yitzhak» true true) ∧
    (passes «rabbi-yitzhak» false false ∧ ¬passes «abba-hanan» false false) := by
  simp [placement,timing]

end Talmud.GateHours
