import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 38b:3-4. Rabbi’s timing condition for debt release is contrasted with the proposed geographical restriction.
MODEL: At a fixed time compare the land-release regime with debt release in two places. The all-places answer keeps the temporal condition but does not require local land release.
-/
namespace Talmud.ReleaseTimeVersusPlace
open Catalog

def test (v : Person) (l a b : Prop) := v=«rabi» ∧ ((l ↔ a) ∧ (l ↔ b))

theorem criterion (l a b : Prop) (h : test «rabi» l a b) :
    (a ↔ b) ∧ ¬test «rabi» l a (¬b) := by
  simp [test] at * <;> grind

theorem boundary (l a b : Prop) (h : test «rabi» l a b) :
    test «rabi» (¬l) (¬a) (¬b) ∧ ¬test «rabi» (¬l) a b := by
  simp [test] at * <;> grind

end Talmud.ReleaseTimeVersusPlace
