import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 11b:14. Rav Ḥisda cites Rabbi Eliezer on acquisition for a designated poor person against delivery to the first poor person encountered.
MODEL: Compare recipients in the field case alone, with one qualified nominee and one first arrival.
-/
namespace Talmud.DesignatedPoor
open Catalog

def test (v : Person) (nominee actual : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ actual=nominee

theorem coincide (n f a : Nat) (h : test «rabbi-eliezer-b-hyrcanus» n a) :
    a=f ↔ n=f := by
  simp [test] at * <;> omega

theorem independent (n f g : Nat) (h : f≠g) :
    ¬(test «rabbi-eliezer-b-hyrcanus» n f ∧ test «rabbi-eliezer-b-hyrcanus» n g) := by
  simp [test] at * <;> omega

end Talmud.DesignatedPoor
