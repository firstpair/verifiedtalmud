import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 8b:14. Judah ben Bava’s five ordinations become six if the report adding Nehemiah is adopted.
MODEL: Assume the added name is distinct and all five undisputed elders count once. Compare the reports against a proposed minimum, not an ordination quorum.
-/
namespace Talmud.OrdinationVariantCount
open Catalog

def test (v : Person) (added : Person) (variant : Prop) (minimum : Nat) := v=«rabbi-yehudah-b-bava» ∧ added=«rabbi-nehemiyah» ∧ (minimum≤5 ∨ variant ∧ minimum≤5+1)

theorem criterion (m : Nat) :
    test «rabbi-yehudah-b-bava» «rabbi-nehemiyah» True m ∧ ¬test «rabbi-yehudah-b-bava» «rabbi-nehemiyah» False m ↔ m=6 := by
  simp [test,«rabbi-yehudah-b-bava»,«rabbi-nehemiyah»] at * <;> grind

theorem boundary (m : Nat) (_h : 0<m) :
    test «rabbi-yehudah-b-bava» «rabbi-nehemiyah» True m ↔ test «rabbi-yehudah-b-bava» «rabbi-nehemiyah» False (m-1) := by
  simp [test,«rabbi-yehudah-b-bava»,«rabbi-nehemiyah»] at * <;> grind

end Talmud.OrdinationVariantCount
