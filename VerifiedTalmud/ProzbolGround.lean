import VerifiedTalmud.Catalog
/-! 37a:2–5. Distinguish exemption for orphans from the need for an interest in land. Compare a perforated pot suspended above ground with a pot resting on a usable site. Leave all other qualifications fixed. -/
namespace Talmud.ProzbolGround
open Catalog

def needed (teacher : Person) (orphan : Prop) := teacher = «shmuel-(amora)» ∧ ¬ orphan
def site (speaker : Person) (stand hole : Prop) := speaker = «rav-yehudah-b-yechezkel» ∧ (stand ∨ hole)

theorem holeMatters (s : Prop) :
    site «rav-yehudah-b-yechezkel» s True ∧ ¬ site «rav-yehudah-b-yechezkel» s False ↔ ¬ s := by
  simp [site]

theorem blocked (o s h : Prop) :
    needed «shmuel-(amora)» o ∧ ¬ site «rav-yehudah-b-yechezkel» s h ↔ ¬o ∧ ¬s ∧ ¬h := by
  simp [site,needed]

theorem exempt (s h : Prop) : ¬ (needed «shmuel-(amora)» True ∧ ¬ site «rav-yehudah-b-yechezkel» s h) := by
  simp [needed]

end Talmud.ProzbolGround
