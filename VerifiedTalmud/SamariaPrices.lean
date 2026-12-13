import VerifiedTalmud.Catalog

namespace Talmud.SamariaPrices
open Catalog
set_option autoImplicit false

def prices (p : Person) (f b s : Nat) := p=«rabbi-shmuel-b-nahmani» ∧ (f=s ∧ b=s+s)

theorem ratio (f b s : Nat) (x : prices «rabbi-shmuel-b-nahmani» f b s) : b-f=s ∧ f+b=s+s+s := by
  unfold prices at *
  grind

theorem split (f b s a c : Nat) (x : prices «rabbi-shmuel-b-nahmani» f b s) (k : a+c=s) : a+(c+c)=f+c ∧ a+(c+c)=b-a := by
  unfold prices at *
  grind

end Talmud.SamariaPrices
