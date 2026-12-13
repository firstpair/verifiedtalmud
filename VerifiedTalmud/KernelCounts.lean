import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 13b:7. Abaye defines three products by pieces per kernel. Dimi's alternative identification of hilka is not combined with this account.
MODEL: Intact counts with no pieces lost.
-/
namespace Talmud.KernelCounts
open Catalog

def pieces (v : Person) (h t s : Nat) :=
  if v = «abaye» then 2*h+3*t+4*s else 0

theorem balance (h t s : Nat) :
    pieces «abaye» h t s = 3*(h+t+s) ↔ h=s := by
  simp [pieces]; omega

theorem ambiguity (h t s : Nat) :
    pieces «abaye» (h+1) t (s+1) = pieces «abaye» h (t+2) s ∧
      h+1+t+(s+1) = h+(t+2)+s := by
  simp [pieces]; omega

theorem recovery (h t s a b c : Nat) (n : h+t+s = a+b+c)
    (p : pieces «abaye» h t s = pieces «abaye» a b c) :
    h = a ↔ s = c := by
  simp [pieces] at p; omega

end Talmud.KernelCounts
