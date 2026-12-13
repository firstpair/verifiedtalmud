import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 39b:4. Rabbi Zeira cites Rav Hisda on the distinct thresholds for turning away and leaving.
MODEL: Track the start and finish of the peace blessing and the times of turning and leaving. Hold the ordinary order of turning before leaving fixed.
-/
namespace Talmud.PeaceBlessingDeparture
open Catalog

def test (v w : Person) (s f t l : Nat) := v=«rav-zera» ∧ w=«rav-chisda» ∧ (s≤f ∧ s≤t ∧ t≤l ∧ f≤l)

theorem criterion (s f t l : Nat) (h : test «rav-zera» «rav-chisda» s f t l) :
    (test «rav-zera» «rav-chisda» s f t t ↔ f≤t) ∧ (t<f → f-t≤l-t) := by
  simp [test,«rav-zera»,«rav-chisda»] at * <;> grind

theorem boundary (s f t l : Nat) (h : test «rav-zera» «rav-chisda» s f t l) :
    test «rav-zera» «rav-chisda» s f t (max f t) ∧ max f t≤l := by
  simp [test,«rav-zera»,«rav-chisda»] at * <;> omega

end Talmud.PeaceBlessingDeparture
