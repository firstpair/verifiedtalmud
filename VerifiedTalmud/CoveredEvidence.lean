import VerifiedTalmud.Catalog

namespace Talmud.CoveredEvidence
open Catalog
set_option autoImplicit false

def explains (p : Person) (two edge roof : Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ (two ∨ (edge ∧ roof))

theorem coveredInsufficient :
    ¬(∀ two edge : Prop, explains «rabbi-yehudah-b-ilai» two edge True → two) := by
  intro h
  exact h False True ⟨rfl, Or.inr ⟨trivial, trivial⟩⟩

theorem secondCase (two edge : Prop) :
    (explains «rabbi-yehudah-b-ilai» two edge True ∧ explains «rabbi-yehudah-b-ilai» two edge False) ↔ two := by
  unfold explains
  grind

end Talmud.CoveredEvidence
