import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 12:1:4. Rabban Shimon ben Gamliel’s loose-fit qualification is cited to explain the permission for a sectional table.
MODEL: Separate permission p and liability l in the reported cases. Treat loose x and driven-in t as exclusive. Use the intervening case of ordinary replacement as prohibited but exempt.
-/
namespace Talmud.LooseTableFit
open Catalog

def test (v : Person) (x t p l : Prop) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (¬(x ∧ t) ∧ (p ↔ x) ∧ (l ↔ t))

theorem criterion (x t p l : Prop) (h : test «rabban-shimon-b-gamliel-(ii)» x t p l) :
    ¬(p ∧ l) ∧ (l → ¬x) := by
  simp [test] at * <;> grind

theorem boundary (x t : Prop) :
    test «rabban-shimon-b-gamliel-(ii)» x t False False ↔ ¬x ∧ ¬t := by
  simp [test] at * <;> grind

end Talmud.LooseTableFit
