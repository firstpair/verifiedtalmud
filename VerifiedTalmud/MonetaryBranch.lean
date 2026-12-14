import VerifiedTalmud.Catalog

namespace Talmud.MonetaryBranch
open Catalog
set_option autoImplicit false

def outcome (p : Person) (i m l : Prop) := p=«rav-shesha-b-rav-idi» ∧ (i → m ∧ ¬l)

theorem exclude (i m l : Prop) (x : outcome «rav-shesha-b-rav-idi» i m l) (h : l ∨ ¬m) : ¬i := by
  unfold outcome at *
  grind

theorem reverse (m l : Prop) : (outcome «rav-shesha-b-rav-idi» True m l ∧ outcome «rav-shesha-b-rav-idi» False m l) ↔ m ∧ ¬l := by
  unfold outcome at *
  grind

end Talmud.MonetaryBranch
