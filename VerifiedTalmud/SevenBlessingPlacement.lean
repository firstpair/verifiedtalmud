import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 40b:3-5. Rabban Shimon ben Gamliel and Rabbi Yishmael son of Rabbi Yohanan ben Beroka extend inclusion to every seven-blessing prayer.
MODEL: In the Sabbath coincidence take x ordinary prayers and y additional prayers. Count placements of the event within the Sabbath blessing under their reading and the preceding limited reading respectively.
-/
namespace Talmud.SevenBlessingPlacement
open Catalog

def test (v w : Person) (x y j l : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ w=«rabbi-yishmael-b-yohanan-b-berokah» ∧ (j=x+y ∧ l=y)

theorem criterion (x y j l : Nat) (q : test «rabban-shimon-b-gamliel-(ii)» «rabbi-yishmael-b-yohanan-b-berokah» x y j l) :
    j-l=x ∧ (j=l ↔ x=0) := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabbi-yishmael-b-yohanan-b-berokah»] at * <;> grind

theorem boundary (x y j l : Nat) (q : test «rabban-shimon-b-gamliel-(ii)» «rabbi-yishmael-b-yohanan-b-berokah» x y j l) :
    2*l<j ↔ y<x := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabbi-yishmael-b-yohanan-b-berokah»] at * <;> grind

end Talmud.SevenBlessingPlacement
