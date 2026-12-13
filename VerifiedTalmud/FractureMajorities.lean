import VerifiedTalmud.Catalog
/-! 76b:17. Rav Pappa combines two measurements reported for the covering of a fracture. Strict majorities only. -/
namespace Talmud.FractureMajorities
open Catalog

def satisfies (p : Person) (coveredWidth width coveredAround around : Nat) :=
  p = «rav-pappa» ∧ width < 2 * coveredWidth ∧ around < 2 * coveredAround

theorem monotone (x y w a u v : Nat) (h : satisfies «rav-pappa» x w y a) (e : x ≤ u) (k : y ≤ v) :
    satisfies «rav-pappa» u w v a := by
  simp [satisfies] at h ⊢
  omega

theorem independent : ¬ satisfies «rav-pappa» 6 10 5 10 ∧ ¬ satisfies «rav-pappa» 5 10 6 10 ∧
    satisfies «rav-pappa» 6 10 6 10 := by unfold satisfies; decide

end Talmud.FractureMajorities
