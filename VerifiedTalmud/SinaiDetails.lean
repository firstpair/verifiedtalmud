import VerifiedTalmud.Catalog

namespace Talmud.SinaiDetails
open Catalog
set_option autoImplicit false

/- MODELING: first availability, not repetitions. Time zero is Sinai. -/
def taught (p : Person) (tent day : Nat) (detail : Bool) :=
  p = «rabbi-akiva» ∨ detail = false ∨ tent ≤ day

theorem distinguishing (t d : Nat) (b : Bool) :
    taught «rabbi-akiva» t d b ∧ ¬ taught «rabbi-yishmael-b-elisha» t d b ↔
      b = true ∧ d < t := by
  simp [taught,show «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» by decide]

theorem identification (t : Nat) :
    (∃ d b, ¬taught «rabbi-yishmael-b-elisha» t d b) ↔ 0 < t := by
  simp [taught,show «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» by decide]
  exact ⟨fun ⟨d,h⟩ => by omega,fun h => ⟨0,h⟩⟩

end Talmud.SinaiDetails
