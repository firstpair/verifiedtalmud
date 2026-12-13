import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 69b:6-9. The Gemara supplies the adult qualification in Rabbi Meir’s view and locates the dispute with Rabbi Yose.
MODEL: Authority to redirect the deposited money alone. Marriage contrasts with betrothal.
-/
namespace Talmud.TrusteeReconstruction
open Catalog

def test (v : Person) (adult married : Prop) := adult ∧ (v=«rabbi-yose-b-chalafta» ∨ married)

theorem dispute (a m : Prop) :
    (test «rabbi-yose-b-chalafta» a m ∧ ¬test «rabbi-meir» a m) ↔ a ∧ ¬m := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem revision (a m : Prop) :
    (m ∧ ¬test «rabbi-meir» a m) ↔ m ∧ ¬test «rabbi-yose-b-chalafta» a m := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.TrusteeReconstruction
