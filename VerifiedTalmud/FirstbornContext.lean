import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 12b:10-11. Rabba bar Avuha limits the cited priestly entitlement for a fit firstborn to the era without sacrifice.
MODEL: Compare the live unblemished case in the two described eras only, without generalizing to every disposition.
-/
namespace Talmud.FirstbornContext
open Catalog

def test (v : Person) (live temple : Prop) := v=«rabbah-b-avuha» ∧ live ∧ ¬temple

theorem contrast (l t : Prop) :
    (l ∧ ¬test «rabbah-b-avuha» l t) ↔ l ∧ t := by
  simp [test] at * <;> grind

theorem discriminate (l : Prop) :
    ¬(test «rabbah-b-avuha» l True ↔ test «rabbah-b-avuha» l False) ↔ l := by
  simp [test] at * <;> grind

end Talmud.FirstbornContext
