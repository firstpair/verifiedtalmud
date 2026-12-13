import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 107a:2-3. Rabba explains the oath through partial admission and temporary postponement of the balance.
MODEL: Track the numerical structure of a partial admission, not the debtor’s actual motives.
-/
namespace Talmud.DeferredAdmission
open Catalog

def test (v : Person) (claim admitted : Nat) := v=«rabbah-b-nachmani» ∧ 0<admitted ∧ admitted<claim

theorem delay (c a : Nat) (h : test «rabbah-b-nachmani» c a) :
    test «rabbah-b-nachmani» c (c-a) ∧ c≥2 := by
  simp [test] at * <;> omega

theorem increase (c a n : Nat) (h : test «rabbah-b-nachmani» c a) :
    test «rabbah-b-nachmani» c (a+n) ↔ n<c-a := by
  simp [test] at * <;> omega

end Talmud.DeferredAdmission
