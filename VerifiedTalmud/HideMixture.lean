import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 88b:17-19. Abaye’s timing rule has a version covering the Mishnah as well as one confined to the baraita about mixed hides.
MODEL: Compare the need for a second Pesaḥ under either scope. Treat sprinkling as one common reference event and exclude simultaneity.
-/
namespace Talmud.HideMixture
open Catalog

def test (v : Person) (broad blemish : Prop) (mix sprinkle : Nat) := v=«abaye» ∧ (broad ∨ blemish) ∧ mix<sprinkle

theorem split (b : Prop) (m s : Nat) :
    (test «abaye» True b m s ∧ ¬test «abaye» False b m s) ↔ ¬b ∧ m<s := by
  simp [test] at * <;> grind

theorem robust (m s : Nat) (b : Prop) :
    (∀ broad : Prop, test «abaye» broad b m s) ↔ b ∧ m<s := by
  constructor
  · intro h; have k:=h False; simp [test] at k; exact k
  · intro h p; exact ⟨rfl,Or.inr h.1,h.2⟩

end Talmud.HideMixture
