import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 34b:28. Rabbi Yohanan ben Zakkai rejects greater rank as the inference from Rabbi Hanina ben Dosa’s answered prayer.
MODEL: Use the servant and minister comparison to test the proposed implication from differential access to superior standing. Hold the two reported prayer outcomes as narrative premises, not a promise.
-/
namespace Talmud.PrayerAccessAnalogy
open Catalog

def test (v w : Person) (a b g : Prop) := v=«rabbi-chanina-b-dosa» ∧ w=«rabban-yochanan-b-zakkai» ∧ (a ∧ ¬b ∧ ¬g)

theorem criterion (a b g : Prop) (h : test «rabbi-chanina-b-dosa» «rabban-yochanan-b-zakkai» a b g) :
    ¬((a ∧ ¬b) → g) ∧ ¬(a → b) := by
  simp [test,«rabbi-chanina-b-dosa»,«rabban-yochanan-b-zakkai»] at * <;> grind

theorem boundary (a b g : Prop) :
    test «rabbi-chanina-b-dosa» «rabban-yochanan-b-zakkai» a b g ∨ test «rabbi-chanina-b-dosa» «rabban-yochanan-b-zakkai» a b (¬g) ↔ a ∧ ¬b := by
  simp [test,«rabbi-chanina-b-dosa»,«rabban-yochanan-b-zakkai»] at * <;> grind

end Talmud.PrayerAccessAnalogy
