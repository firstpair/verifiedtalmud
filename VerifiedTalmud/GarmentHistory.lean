import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 6a:13-14. Rav Naḥman proposes an observed seizure. The reply supplies an intervening departure and a rental claim.
MODEL: Track whether both initial joint holding and later sole holding are observed. The two histories differ by an unobserved interval.
-/
namespace Talmud.GarmentHistory
open Catalog

def test (v : Person) (initial sole gap : Prop) := v=«rav-nachman-b-yaakov» ∧ initial ∧ sole ∧ ¬gap

theorem underdetermined (i j : Prop) (a : i) (b : j) :
    test «rav-nachman-b-yaakov» i j False ∧ ¬test «rav-nachman-b-yaakov» i j True := by
  simp [test] at * <;> grind

theorem exclusion (i j g : Prop) :
    (i ∧ j ∧ ¬test «rav-nachman-b-yaakov» i j g) ↔ i ∧ j ∧ g := by
  simp [test] at * <;> grind

end Talmud.GarmentHistory
