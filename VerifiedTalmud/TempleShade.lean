import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 26a:2-3. Abaye cites teaching in the Sanctuary’s shade. Rava treats exterior shade as outside the intended function.
MODEL: Test the example as potential evidence about intended but unavoidable benefit. No general permission is inferred.
-/
namespace Talmud.TempleShade
open Catalog

def test (v : Person) (intended unavoidable exterior : Prop) := intended ∧ unavoidable ∧ (v=«abaye» ∨ ¬exterior)

theorem undercut (i u e : Prop) :
    test «abaye» i u e ∧ ¬test «rava» i u e ↔ i ∧ u ∧ e := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem necessary (e : Prop) :
    (∀ i u, test «abaye» i u e → test «rava» i u e) ↔ ¬e := by
  constructor
  · intro h; have k:=h True True; simpa [test,«abaye»,«rava»] using k
  · intro h i u; simp [test,h]

end Talmud.TempleShade
