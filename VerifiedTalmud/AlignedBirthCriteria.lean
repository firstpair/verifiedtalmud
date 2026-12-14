import VerifiedTalmud.Catalog

namespace Talmud.AlignedBirthCriteria
open Catalog
set_option autoImplicit false

def headFirst (p : Person) (h m t : Nat) := p=«rava» ∧ (h≤t ∧ t<m)

theorem gap (h m t : Nat) (x : headFirst «rava» h m t) : h<m ∧ headFirst «rava» h m h := by
  unfold headFirst at *
  grind

theorem length (h m t : Nat) (x : headFirst «rava» h m t) (k : m=h+1) : t=h ∧ ¬headFirst «rava» h m (t+1) := by
  unfold headFirst at *
  grind

end Talmud.AlignedBirthCriteria
