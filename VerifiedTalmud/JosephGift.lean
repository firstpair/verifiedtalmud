import VerifiedTalmud.Catalog

namespace Talmud.JosephGift
open Catalog

/- SOURCE: Shabbat 10b:7.
MODELING: For Rav’s illustration, measure Jacob’s allocation to Joseph as the common amount plus two sela by weight. Examine only the arithmetic of unequal gifts. This makes no claim that a numerical threshold predicts envy. -/

def amount (child : Person) (base : Nat) := if child=«joseph» then base+2 else base

theorem persistent (p : Person) (h : p≠«joseph») (b n : Nat) : amount «joseph» b + n - (amount p b + n) = 2 := by
  simp [amount,h]; omega

theorem cost (p : Person) (h : p≠«joseph») (n b k : Nat) : n*amount p b + k = n*amount «joseph» b ↔ k=2*n := by
  simp [amount,h,Nat.mul_add]; omega

end Talmud.JosephGift
