import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 8a:6. Simeon’s rationale versus Judah’s categorical reading in :4–6, qualified by :8–9.
MODEL: Two cases only. Trembling removes the first concern, but bundling independently requires separate priests.
-/
namespace Talmud.BundlingException
open Catalog

def joint (v : Person) (trembling separate : Prop) :=
  v=«shimon-bar-yochai» ∧ trembling ∧ separate

theorem separateCases (t s : Prop) :
    (joint «shimon-bar-yochai» t s ∧ ¬joint «rabbi-yehudah-b-ilai» t s) ↔ t ∧ s := by
  simp [joint,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»]

theorem masked (s : Prop) :
    (∀ t, joint «shimon-bar-yochai» t s ↔ joint «rabbi-yehudah-b-ilai» t s) ↔ ¬s := by
  simp [joint,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»]; exact ⟨fun h => h True trivial, fun h _ _ => h⟩

end Talmud.BundlingException
