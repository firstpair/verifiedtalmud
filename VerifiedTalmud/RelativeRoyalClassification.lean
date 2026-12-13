import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 51b:17-19. Ben Netzer is classified differently against Ahasuerus and against ordinary bandits.
MODEL: Represent only the comparative hierarchy by integral ranks in increasing order. No inference about consent from the status of any person.
-/
namespace Talmud.RelativeRoyalClassification
open Catalog

def test (v : Person) (b n a : Nat) := v=«ahasuerus» ∧ (b<n ∧ n<a)

theorem criterion (b n a : Nat) (h : test «ahasuerus» b n a) :
    2≤a-b ∧ (a-b=2 ↔ n=b+1 ∧ a=n+1) := by
  simp [test] at * <;> grind

theorem boundary (b n a k : Nat) (h : test «ahasuerus» b n a) :
    test «ahasuerus» b (n+k) a ↔ k<a-n := by
  simp [test] at * <;> grind

end Talmud.RelativeRoyalClassification
