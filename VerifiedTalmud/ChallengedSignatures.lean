import VerifiedTalmud.Catalog

namespace Talmud.ChallengedSignatures
open Catalog
set_option autoImplicit false

def record (w c d a r : Prop) := ((a → c ∧ d) ∧ (w ∨ a → ¬r))

theorem remaining_channel (w c d a r : Prop) (x : record w c d a r) (h : w ∨ a) (k : ¬c ∨ ¬d) : w ∧ ¬a ∧ ¬r := by
  unfold record at *
  grind

theorem one_way (c d : Prop) : (∃ a : Prop, record False c d a True) ∧ (∀ a : Prop, record False c d a True → ¬a) := by
  unfold record at *
  exact ⟨⟨False, by grind⟩,by grind⟩

end Talmud.ChallengedSignatures
