import VerifiedTalmud.Catalog

namespace Talmud.EzraFlanks
open Catalog
set_option autoImplicit false

def ezra (p : Person) (l r c : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (l=6 ∧ r=l ∧ c=l)

theorem sides (l r c : Nat) (h : ezra «rav-yehudah-b-yechezkel» l r c) : l+r=c+c ∧ c<l+r := by
  unfold ezra at *
  grind

theorem center (l r c n : Nat) (h : ezra «rav-yehudah-b-yechezkel» l r c) (y : n=l+r+1) : n-c=c+1 ∧ n≠c+c := by
  unfold ezra at *
  grind

end Talmud.EzraFlanks
