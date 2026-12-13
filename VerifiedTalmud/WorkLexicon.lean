import VerifiedTalmud.Catalog

namespace Talmud.WorkLexicon
open Catalog
set_option autoImplicit false

def count (p : Person) (s w : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ (s+w=39)

theorem replace (s w : Nat) (h : count «rebbi-yose-b-rebbu-abun» s w) : 39-w=s ∧ (w=39 ↔ s=0) := by
  unfold count at *
  grind

theorem difference (s w a b : Nat) (x : count «rebbi-yose-b-rebbu-abun» s w) (y : count «rebbi-yose-b-rebbu-abun» a b) : (s<a ↔ b<w) ∧ w-b=a-s := by
  unfold count at *
  grind

end Talmud.WorkLexicon
