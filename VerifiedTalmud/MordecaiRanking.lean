import VerifiedTalmud.Catalog

namespace Talmud.MordecaiRanking
open Catalog
set_option autoImplicit false

def lists (p : Person) (k a b : Nat) := p=«rav-yosef-b-chiyya» ∧ (a=k+4 ∧ b=k+5)

theorem drop (k a b : Nat) (x : lists «rav-yosef-b-chiyya» k a b) : b=a+1 ∧ b-k=5 := by
  unfold lists at *
  grind

theorem normalize (k a b l u v : Nat) (x : lists «rav-yosef-b-chiyya» k a b) (y : lists «rav-yosef-b-chiyya» l u v) : a+v=b+u ∧ (u=b ↔ l=k+1) := by
  unfold lists at *
  grind

end Talmud.MordecaiRanking
