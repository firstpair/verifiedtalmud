import VerifiedTalmud.Catalog

namespace Talmud.BorrowedWhite
open Catalog
set_option autoImplicit false

def immersion (p : Person) (b s t : Nat) := p=«rabbi-yannai-b-yishmael» ∧ (t=b+s)

theorem boxed (b s t : Nat) (h : immersion «rabbi-yannai-b-yishmael» b s t) : (b=t ↔ s=0) ∧ (b<t ↔ 0<s) := by
  unfold immersion at *
  grind

theorem storage (b s t k : Nat) (h : immersion «rabbi-yannai-b-yishmael» b s t) (x : k≤b) : immersion «rabbi-yannai-b-yishmael» (b-k) (s+k) t ∧ t-(b-k)=s+k := by
  unfold immersion at *
  grind

end Talmud.BorrowedWhite
