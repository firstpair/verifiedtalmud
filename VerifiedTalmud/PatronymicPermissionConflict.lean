import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 16a:7-9. Rabbi Dosa reports Haggai’s prohibition but identifies a younger brother supporting permission.
MODEL: Limit possible sources of the patronymic report to the two brothers. Require a consistent ruling from each and let the first flag indicate that Dosa was named explicitly.
-/
namespace Talmud.PatronymicPermissionConflict
open Catalog

def test (v w : Person) (e d p : Prop) := v=«rabbi-dosa-b-harkinas» ∧ w=«haggai» ∧ ((e → d) ∧ (p ↔ ¬d))

theorem criterion (d : Prop) (h : test «rabbi-dosa-b-harkinas» «haggai» False d True) :
    ¬d ∧ ¬test «rabbi-dosa-b-harkinas» «haggai» True d True := by
  simp [test,«rabbi-dosa-b-harkinas»,«haggai»] at * <;> grind

theorem boundary (d p : Prop) (q : test «rabbi-dosa-b-harkinas» «haggai» False d p) :
    test «rabbi-dosa-b-harkinas» «haggai» False (¬d) (¬p) ∧ ¬test «rabbi-dosa-b-harkinas» «haggai» False (¬d) p := by
  simp [test,«rabbi-dosa-b-harkinas»,«haggai»] at * <;> grind

end Talmud.PatronymicPermissionConflict
