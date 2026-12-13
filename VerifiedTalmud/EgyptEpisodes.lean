import VerifiedTalmud.Catalog

namespace Talmud.EgyptEpisodes
open Catalog
set_option autoImplicit false

def episodes (p : Person) (r f n : Nat) := p=«shimon-bar-yochai» ∧ (r=3 ∧ f=r ∧ n+f=r)

theorem sample (r f n a b : Nat) (x : episodes «shimon-bar-yochai» r f n) (h : a+b=r) (g : a≤2 ∧ b≤2) : n=0 ∧ (a=1 ∧ b=2 ∨ a=2 ∧ b=1) := by
  unfold episodes at *
  grind

theorem extension (r f n a b : Nat) (x : episodes «shimon-bar-yochai» r f n) (h : b≤a) : (r+a=f+b ↔ a=b) ∧ (f+b<r+a ↔ b<a) := by
  unfold episodes at *
  grind

end Talmud.EgyptEpisodes
