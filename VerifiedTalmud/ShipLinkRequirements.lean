import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 101b:6-8. Shmuel distinguishes effective attachment on Sabbath from the additional iron-chain requirement in the impurity case.
MODEL: Assume the other conditions of both cases. Compare only mechanical adequacy and material qualification.
-/
namespace Talmud.ShipLinkRequirements
open Catalog

def test (v : Person) (h m i : Prop) := v=«shmuel-(amora)» ∧ (h ∧ (i → m))

theorem criterion (h m : Prop) :
    test «shmuel-(amora)» h m False ∧ ¬test «shmuel-(amora)» h m True ↔ h ∧ ¬m := by
  simp [test] at * <;> grind

theorem boundary (h m : Prop) (h₁ : test «shmuel-(amora)» h m True) :
    test «shmuel-(amora)» h (¬m) False ∧ ¬test «shmuel-(amora)» (¬h) m False := by
  simp [test] at * <;> grind

end Talmud.ShipLinkRequirements
