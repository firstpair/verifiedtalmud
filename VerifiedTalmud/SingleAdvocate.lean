import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:9:3. One favorable aspect of one angel in this world. In the next world Abbahu explains the tied scale by removing one demerit.
MODEL: Keep the two illustrations distinct. Count equally weighted entries only in the second.
-/
namespace Talmud.SingleAdvocate
open Catalog

def speaksFor (v : Person) (yes : Nat) :=
  v = «rabbi-eliezer-b-r-yose-hagelili» ∧ 0 < yes

def after (v : Person) (good bad : Nat) :=
  if v = «rabbi-abahu» ∧ good = bad then bad - 1 else bad

theorem minority (y n : Nat) (total : y+n=1000) :
    (speaksFor «rabbi-eliezer-b-r-yose-hagelili» y ∧ y<n) ↔ 1≤y ∧ y<500 := by
  simp [speaksFor]; omega

theorem reverses (g b : Nat) :
    (g≤b ∧ after «rabbi-abahu» g b < g) ↔ g=b ∧ g>0 := by
  simp [after]; split <;> omega

theorem margin (n : Nat) (h : n>0) :
    after «rabbi-abahu» n n + 1 = n := by
  simp [after]; omega

end Talmud.SingleAdvocate
