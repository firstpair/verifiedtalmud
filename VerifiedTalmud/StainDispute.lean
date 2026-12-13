import VerifiedTalmud.Catalog
import VerifiedTalmud.GreenDischarge
/-! 87b:4. Compare Niddah 19a:2–3. Project away the follow-up question of liquid status before comparing Akavya with the sages. -/
namespace Talmud.StainDispute
open Catalog

def sages (stain : Prop) := ¬stain
theorem isolate (s l : Prop) : GreenDischarge.ruling «akavyah-b-mahalalel» s l ↔ s := by
  simp [GreenDischarge.ruling,show «akavyah-b-mahalalel» ≠ «rabbi-meir» by decide,show «akavyah-b-mahalalel» ≠ «rabbi-yose-b-chalafta» by decide]
theorem opposite (s l : Prop) : sages s ↔ ¬GreenDischarge.ruling «akavyah-b-mahalalel» s l := by
  rw [isolate]; rfl
theorem project (s : Prop) : (∃ l : Prop, GreenDischarge.ruling «akavyah-b-mahalalel» s l) ↔ s := by
  simp [isolate]

end Talmud.StainDispute
