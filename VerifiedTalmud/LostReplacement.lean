import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 23a:10. Rav’s reported reconstruction makes Rabbi treat an offering designated in place of a lost one like the lost offering itself.
MODEL: Compare which remainder receives the lost-offering rule in two classes of independent cases. Hold recovery before atonement fixed.
-/
namespace Talmud.LostReplacement
open Catalog

def test (v : Person) (originalUsed replacementUsed : Nat) := if v=«rabi» then replacementUsed+originalUsed else replacementUsed

theorem difference (a b : Nat) :
    test «rabi» a b-b=a := by
  simp [test] at * <;> omega

theorem identification (a b x y : Nat) (h : test «rabi» a b=test «rabi» x y) :
    b=y ↔ a=x := by
  simp [test] at * <;> omega

end Talmud.LostReplacement
