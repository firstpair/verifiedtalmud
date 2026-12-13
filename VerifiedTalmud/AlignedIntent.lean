import VerifiedTalmud.Catalog

namespace Talmud.AlignedIntent
open Catalog
set_option autoImplicit false

def target (p : Person) (h e d : Nat) := p=«rabbi-chiyya» ∧ d=h ∨ p=«shimon-b-chalafta» ∧ d=e

theorem common (h e : Nat) : (∃ d, target «rabbi-chiyya» h e d ∧ target «shimon-b-chalafta» h e d) ↔ h=e := by
  have diff : «rabbi-chiyya» ≠ «shimon-b-chalafta» := by decide
  unfold target
  constructor
  · rintro ⟨d,x,y⟩
    grind
  · intro x
    exact ⟨h,by grind⟩

theorem test (h e d k : Nat) (a : target «rabbi-chiyya» h e d) (b : target «shimon-b-chalafta» h e k) : (d≠k ↔ h≠e) ∧ (d=k → target «shimon-b-chalafta» h e d) := by
  have distinct : «rabbi-chiyya» ≠ «shimon-b-chalafta» := by decide
  unfold target at *
  grind

end Talmud.AlignedIntent
