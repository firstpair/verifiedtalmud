import VerifiedTalmud.Catalog
/-! 84b:15–16. DISTINCTION Zeira’s reading before the essential text. The two qualifications are an exclusion and an ordinary condition. -/
namespace Talmud.WrittenConditions
open Catalog

def invalid (p : Option Person) (written exclusion : Bool) :=
  exclusion = true ∨ (written = true ∧ p = some «rabi»)

theorem dispute (w e : Bool) :
    (invalid (some «rabi») w e ∧ ¬invalid none w e) ↔ w = true ∧ e = false := by
  cases w <;> cases e <;> simp [invalid]

theorem form (e : Bool) :
    (invalid (some «rabi») true e ↔ invalid (some «rabi») false e) ↔ e = true := by
  simp [invalid]

end Talmud.WrittenConditions
