import VerifiedTalmud.Catalog

namespace Talmud.SoleHeirEvidence
open Catalog
set_option autoImplicit false

def test (p : Person) (h s : Nat) := p=«rabbi-bannaah» ∧ (h<10 ∧ s<10)

theorem identify (h s : Nat) (x : test «rabbi-bannaah» h s) (y : ∀ i : Nat, i<10 → i≠s → i≠h) : s=h := by
  apply Classical.byContradiction
  intro ne
  exact y h x.2.1 (Ne.symm ne) rfl

theorem uncertainty (s : Nat) (x : s<10) : ∃ h : Nat, test «rabbi-bannaah» h s ∧ h≠s := by
  by_cases z : s=0
  · exact ⟨1,⟨rfl,by omega,x⟩,by omega⟩
  · exact ⟨0,⟨rfl,by omega,x⟩,Ne.symm z⟩

end Talmud.SoleHeirEvidence
