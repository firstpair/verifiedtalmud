import VerifiedTalmud.Catalog
/-! 3:1:13. Ordered times and the particular ground-placement objection transmitted by Simon. Does not classify other grounds for prohibition. -/
namespace Talmud.EveningReturn
open Catalog

def objection (p : Person) (removed sundown returned : Nat) (ground : Prop) :=
  p = «rebbi-simon-b-thaddeus» ∧ removed < sundown ∧ sundown ≤ returned ∧ ground

theorem sameSide (r s b : Nat) (g : Prop) (h : b < s ∨ s ≤ r) :
    ¬ objection «rebbi-simon-b-thaddeus» r s b g := by
  simp [objection]
  omega

theorem isolate (r s b : Nat) (h : r < s) (k : s ≤ b) (g : Prop) :
    objection «rebbi-simon-b-thaddeus» r s b g ↔ g := by simp [objection,h,k]

end Talmud.EveningReturn
