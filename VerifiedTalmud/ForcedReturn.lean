import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 41b:20-25. The successive readings of Rav Naḥman in Shmuel’s name end by restricting a willing departure followed by forced return.
MODEL: Compare the rejected reading keyed to forced return alone with the final two-leg requirement for full restoration.
-/
namespace Talmud.ForcedReturn
open Catalog

def restored (v : Person) (outForced backForced : Prop) :=
  v=«shmuel-(amora)» ∧ outForced ∧ backForced

theorem discriminator (o b : Prop) :
    ¬ (restored «shmuel-(amora)» o b ↔ b) ↔ ¬o ∧ b := by
  simp [restored]; grind

theorem insufficient (o : Prop) :
    (∀ b : Prop, restored «shmuel-(amora)» o b ↔ b) ↔ o := by
  simp [restored]; constructor
  · intro h; simpa using h True
  · intro k; simp [k]

end Talmud.ForcedReturn
