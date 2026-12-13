import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 28b:8. The two versions of Rav Shmuel bar Yehuda reverse the manual and medicinal alternatives.
MODEL: Model the variants as textual permissions only, with no medical application.
-/
namespace Talmud.SabbathVersionReversal
open Catalog

def test (v : Person) (r h m : Prop) := v=«rav-shmuel-b-yehudah» ∧ (r ∧ m ∧ ¬h ∨ ¬r ∧ h ∧ ¬m)

theorem criterion (h m : Prop) :
    (test «rav-shmuel-b-yehudah» True h m ∨ test «rav-shmuel-b-yehudah» False h m) ↔ (h ↔ ¬m) := by
  simp [test] at * <;> grind

theorem boundary (h m : Prop) :
    test «rav-shmuel-b-yehudah» True h m ↔ test «rav-shmuel-b-yehudah» False m h := by
  simp [test] at * <;> grind

end Talmud.SabbathVersionReversal
