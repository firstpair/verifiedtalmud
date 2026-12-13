import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 73a:5. Rav takes five se’a per sela between the Sura rate of four and Kafri’s six.
MODEL: Scale the reported rates with the money advanced. Compare grain quantities only, with transit risk as in the account.
-/
namespace Talmud.SuraWheat
open Catalog

def deal (v : Person) (cash qty : Nat) :=
  v=«rav» ∧ qty=5*cash

theorem midpoint (n q : Nat) (a : 4*n≤q) (b : q≤6*n) :
    deal «rav» n q ↔ q-4*n=6*n-q := by
  simp [deal]; omega

theorem minimax (n q x : Nat) (h : deal «rav» n q) :
    max (x-4*n) (6*n-x)≤max (q-4*n) (6*n-q) ↔ x=q := by
  unfold deal at h; omega

end Talmud.SuraWheat
