import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 6:4:4. Rabbi Eudaimon brother of Rabbi Yose asks whether interrupted trellis status returns after rebuilding.
MODEL: Fix eleven vines with the middle one lost. Distinguish a standing fence never lost from a restored one. The switch leaves the proposed revival open.
-/
namespace Talmud.TrellisRestorationQuestion
open Catalog

def test (v : Person) (r f s : Prop) := v=«rebbi-eudaimon-the-brother-of-rebbi-yose» ∧ (f ∧ (s → r))

theorem criterion (f s : Prop) :
    test «rebbi-eudaimon-the-brother-of-rebbi-yose» True f s ∧ ¬test «rebbi-eudaimon-the-brother-of-rebbi-yose» False f s ↔ f ∧ s := by
  simp [test] at * <;> grind

theorem boundary (r s : Prop) :
    test «rebbi-eudaimon-the-brother-of-rebbi-yose» r True False ∧ ¬test «rebbi-eudaimon-the-brother-of-rebbi-yose» r True s ↔ s ∧ ¬r := by
  simp [test] at * <;> grind

end Talmud.TrellisRestorationQuestion
