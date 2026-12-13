import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 28a:10. Rabbah extends a classification from fifty toward sixty and explains its omission by respect for Samuel of Ramah.
MODEL: Model only the difference between a single-age reference and a range. Leave the status of the upper endpoint as a parameter.
-/
namespace Talmud.OmittedAgeInterval
open Catalog

def test (v : Person) (extended inclusive : Prop) (age : Nat) := v=«rabbah-b-nachmani» ∧ (age=50 ∨ extended ∧ 50≤age ∧ (age<60 ∨ inclusive ∧ age=60))

theorem criterion (n : Nat) :
    test «rabbah-b-nachmani» True False n ∧ ¬test «rabbah-b-nachmani» False False n ↔ 50<n ∧ n<60 := by
  simp [test] at * <;> grind

theorem boundary (n : Nat) :
    test «rabbah-b-nachmani» True True n ∧ ¬test «rabbah-b-nachmani» True False n ↔ n=60 := by
  simp [test] at * <;> grind

end Talmud.OmittedAgeInterval
