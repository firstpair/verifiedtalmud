import VerifiedTalmud.Catalog
/-! 35b:9–10. EXEGESIS The report about hospitality requires the sacred reading of Abraham’s form of address. -/
namespace Talmud.HospitalityReading
open Catalog

def basis (reporter source : Person) (sacred : Bool) :=
  reporter = «rav-yehudah-b-yechezkel» ∧ source = «rav» ∧ sacred = true
def reading (reader : Option Person) (subject : Person) (sacred : Bool) :=
  subject = «abraham» ∧ ((reader = some «rabbi-elazar-b-azaryah» ∧ sacred = true) ∨ (reader = none ∧ sacred = false))

theorem necessary (reader : Option Person) (s : Bool) (h : reading reader «abraham» s) :
    basis «rav-yehudah-b-yechezkel» «rav» s ↔ reader = some «rabbi-elazar-b-azaryah» := by
  unfold reading at h; unfold basis; grind

theorem position : (∃ s, reading (some «rabbi-elazar-b-azaryah») «abraham» s ∧ basis «rav-yehudah-b-yechezkel» «rav» s) ∧
    ¬ basis «rav-yehudah-b-yechezkel» «rav» false := by
  exact ⟨⟨true,by unfold reading; decide,by unfold basis; decide⟩,by unfold basis; decide⟩

end Talmud.HospitalityReading
