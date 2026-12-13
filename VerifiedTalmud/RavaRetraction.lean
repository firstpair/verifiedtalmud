import VerifiedTalmud.Catalog

namespace Talmud.RavaRetraction
open Catalog

/- SOURCE: Temurah 19b:8–9.
MODELING: The male designated for value supplies the test case. Represent the transfer from value to inherent sanctity as a premise, not a universal rule about all dedications. -/

def report (via source : Person) (v i : Prop) :=
  via = «rav-yehudah-b-yechezkel» ∧ source = «rav» ∧ (v → i)
def position (p : Person) (later : Bool) (inherent : Prop) :=
  p = «rava» ∧ (inherent ↔ later = true)

theorem forced (v i : Prop) (h : report «rav-yehudah-b-yechezkel» «rav» v i) (hv : v) :
    position «rava» true i ∧ ¬ position «rava» false i := by
  simp [position,h.2.2 hv]

theorem oldCompatible (v : Prop) :
    (∃ i, position «rava» false i ∧ report «rav-yehudah-b-yechezkel» «rav» v i) ↔ ¬ v := by
  constructor
  · rintro ⟨i,p,r⟩ e
    exact Bool.noConfusion (p.2.mp (r.2.2 e))
  · exact fun h => ⟨False,by simp [position,report,h]⟩

theorem retraction (i : Prop) :
    ¬ (position «rava» true i ∧ position «rava» false i) := by
  simp [position]

end Talmud.RavaRetraction
