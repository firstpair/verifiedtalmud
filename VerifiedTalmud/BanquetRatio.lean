import VerifiedTalmud.Catalog

namespace Talmud.BanquetRatio
open Catalog
set_option autoImplicit false

def banquet (p : Person) (f d : Nat) := p=«rabbi-meir» ∧ (d<f)

theorem dominance (f d : Nat) (x : banquet «rabbi-meir» f d) : d+d<f+d ∧ f+d<f+f := by
  unfold banquet at *
  grind

theorem combine (f d a b : Nat) (x : banquet «rabbi-meir» f d) (k : banquet «rabbi-meir» a b) : banquet «rabbi-meir» (f+a) (d+b) ∧ (f+a)-(d+b)=(f-d)+(a-b) := by
  unfold banquet at *
  grind

end Talmud.BanquetRatio
