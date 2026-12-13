import VerifiedTalmud.Catalog

namespace Talmud.SevenInquiries
open Catalog
set_option autoImplicit false

def notice (p : Person) (a n : Nat) (w : Prop) := p=«shimon-bar-yochai» ∧ (w ∧ a=n)

theorem specific (a n b : Nat) (w : Prop) (x : notice «shimon-bar-yochai» a n w) (y : a≠b) : ¬notice «shimon-bar-yochai» b n w ∧ ¬notice «shimon-bar-yochai» a b w := by
  unfold notice at *
  grind

theorem insufficient (a b : Nat) (h : a≠b) : notice «shimon-bar-yochai» a a True ∧ ¬notice «shimon-bar-yochai» a b True ∧ ¬notice «shimon-bar-yochai» a a False := by
  unfold notice at *
  grind

end Talmud.SevenInquiries
