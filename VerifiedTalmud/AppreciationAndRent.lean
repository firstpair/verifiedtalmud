import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 4:1:3. The passage distinguishes price appreciation and rent under Rabbi Yehuda and Rabbi Meir.
MODEL: Compare first-party receipts using a variable second-party share of rent. No equal division assumed.
-/
namespace Talmud.AppreciationAndRent
open Catalog

def test (v : Person) (a r s p : Nat) := s≤r ∧ (v=«rabbi-yehudah-b-ilai» ∧ p=a+r ∨ v=«rabbi-meir» ∧ p=r-s)

theorem criterion (a r s p q : Nat) (h : test «rabbi-yehudah-b-ilai» a r s p) (k : test «rabbi-meir» a r s q) :
    p-q=a+s := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

theorem boundary (a r s p q : Nat) (h : test «rabbi-yehudah-b-ilai» a r s p) (k : test «rabbi-meir» a r s q) :
    p=q ↔ a=0 ∧ s=0 := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

end Talmud.AppreciationAndRent
