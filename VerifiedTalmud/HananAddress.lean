import VerifiedTalmud.Catalog

namespace Talmud.HananAddress
open Catalog
set_option autoImplicit false

def warning (speaker target : Person) (contract risk : Prop) :=
  speaker = «abba-hanan» ∧
    ((target = «rabbi-meir» ∧ contract) ∨ (target = «rabbi-hanina-b-antigonos» ∧ risk))

theorem both (c r : Prop) :
    warning «abba-hanan» «rabbi-meir» c r ∧ warning «abba-hanan» «rabbi-hanina-b-antigonos» c r ↔ c ∧ r := by
  have h : «rabbi-meir» ≠ «rabbi-hanina-b-antigonos» := by decide
  unfold warning
  grind

theorem notUnique : ∃ c r : Prop, warning «abba-hanan» «rabbi-meir» c r ∧
    warning «abba-hanan» «rabbi-hanina-b-antigonos» c r := by
  exact ⟨True, True, by simp [warning]⟩

end Talmud.HananAddress
