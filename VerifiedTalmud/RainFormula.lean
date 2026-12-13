import VerifiedTalmud.Catalog
/-! 3:5:2. DISPUTE The first comparison with betrothal before the later qualification about stringency. Test only the conditional and deferred formulations. -/
namespace Talmud.RainFormula
open Catalog

def applies (p : Person) (deferred doubled rain : Bool) :=
  rain = true ∨ (p = «rabbi-meir» ∧ deferred = false ∧ doubled = false)

theorem contrast (other : Person) (ne : other ≠ «rabbi-meir») (d b r : Bool) :
    (applies «rabbi-meir» d b r ∧ ¬applies other d b r) ↔ d = false ∧ b = false ∧ r = false := by
  cases r <;> simp [applies,ne]

theorem after (r b : Bool) : applies «rabbi-meir» true b r ↔ r = true := by simp [applies]

end Talmud.RainFormula
