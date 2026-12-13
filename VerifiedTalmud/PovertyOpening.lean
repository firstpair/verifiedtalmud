import VerifiedTalmud.Catalog

namespace Talmud.PovertyOpening
open Catalog
set_option autoImplicit false

def ground (authority : Person) (foreseeable blocksAid wouldRefrain : Prop) :=
  authority = «rabbi-meir» ∧ foreseeable ∧ blocksAid ∧ wouldRefrain

theorem effect (b r : Prop) :
    ground «rabbi-meir» True b r ∧ ¬ground «rabbi-meir» False b r ↔ b ∧ r := by
  simp [ground]

theorem not_automatic :
    ∃ b : Prop, ground «rabbi-meir» True b True ∧ ¬ground «rabbi-meir» True b False := by
  exact ⟨True,by simp [ground]⟩

end Talmud.PovertyOpening
