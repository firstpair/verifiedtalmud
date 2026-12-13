import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 88b:10-12. Levi contrasts the divine blessing and rebuke counts with the reversed counts attributed to Moses.
MODEL: Use the reported inclusive letter spans, not word or verse counts. Consider weighted copies of the two profiles.
-/
namespace Talmud.LetterContrast
open Catalog

def blessings (reader speaker : Person) (a b : Nat) :=
  if reader=«rabbi-levi» ∧ speaker=«moses» then 22*a+8*b else 0
def rebukes (a b : Nat) := 8*a+22*b

theorem balance (a b : Nat) :
    blessings «rabbi-levi» «moses» a b = rebukes a b ↔ a=b := by
  simp [blessings,rebukes]; omega

theorem excess (a b : Nat) :
    blessings «rabbi-levi» «moses» a b - rebukes a b=14*(a-b) := by
  simp [blessings,rebukes]; omega

end Talmud.LetterContrast
