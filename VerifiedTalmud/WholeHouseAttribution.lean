import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 25b:18-21. The suggested reversal of the second baraita is justified by the whole-house view of Rabbi Shimon ben Elazar.
MODEL: Use corrected attribution and treat removal as sufficient for both. Otherwise compare cases behind the bed or in front at distance d, excluding placement beneath it.
-/
namespace Talmud.WholeHouseAttribution
open Catalog

def test (v : Person) (r b : Prop) (d : Nat) := r ∧ (v=«rabban-shimon-b-gamliel-(ii)» ∨ v=«rabbi-shimon-b-elazar») ∨ v=«rabban-shimon-b-gamliel-(ii)» ∧ (b ∨ 4≤d)

theorem criterion (r b : Prop) (d : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» r b d ∧ ¬test «rabbi-shimon-b-elazar» r b d ↔ ¬r ∧ (b ∨ 4≤d) := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabbi-shimon-b-elazar»] at * <;> grind

theorem boundary (r d : Prop) (x y : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» r d (x+y) ∧ ¬test «rabban-shimon-b-gamliel-(ii)» r d x ↔ ¬r ∧ ¬d ∧ x<4 ∧ 4-x≤y := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabbi-shimon-b-elazar»] at * <;> grind

end Talmud.WholeHouseAttribution
