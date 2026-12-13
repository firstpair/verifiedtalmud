import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 37a:13-14. Rabban Gamliel prescribes three blessings. Rabbi Akiva follows the majority and says one abridged blessing after dates.
MODEL: Count independent meals, ignoring unrelated blessings.
-/
namespace Talmud.DateBlessings
open Catalog

def test (v : Person) (meals : Nat) := if v=«rabban-gamliel» then 3*meals else meals

theorem difference (n : Nat) :
    test «rabban-gamliel» n-test «rabbi-akiva» n=2*n := by
  simp [test,«rabban-gamliel»,«rabbi-akiva»] at * <;> omega

theorem coincidence (n m : Nat) :
    test «rabban-gamliel» n=test «rabbi-akiva» m ↔ m=3*n := by
  simp [test,«rabban-gamliel»,«rabbi-akiva»] at * <;> omega

end Talmud.DateBlessings
