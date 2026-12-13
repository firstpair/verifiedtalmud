import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 5:6:1. Rabban Gamliel voluntarily accepts the lower wheat rate for his sharecroppers.
MODEL: Use a common quantity and compare the two prices. The passage explicitly denies that this precaution states the general law.
-/
namespace Talmud.SharecropperCheapRate
open Catalog

def test (v : Person) (a b p : Nat) := v=«rabban-gamliel» ∧ (p=min a b)

theorem criterion (a b p : Nat) (h : test «rabban-gamliel» a b p) :
    (a-p)+(b-p)=max a b-p := by
  simp [test] at * <;> omega

theorem boundary (a b p k : Nat) (h : test «rabban-gamliel» a b p) :
    test «rabban-gamliel» (a+k) (b+k) (p+k) ∧ test «rabban-gamliel» b a p := by
  simp [test] at * <;> omega

end Talmud.SharecropperCheapRate
