import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 6:1:13. The comparison between Rabban Shimon ben Gamliel and Rabbi Yehuda distinguishes mere preparation from independently adjusting material.
MODEL: Test the proposed analogy by requiring both adjustment and recognition of its independent effect as alternatives to completion. Do not identify the transmitter from the English gloss.
-/
namespace Talmud.IndependentTextileWork
open Catalog

def test (v w : Person) (p a r : Prop) := v=«rabban-shimon-b-gamliel-(ii)» ∧ w=«rabbi-yehudah-b-ilai» ∧ (p ∨ (a ∧ r))

theorem criterion (p a r : Prop) :
    test «rabban-shimon-b-gamliel-(ii)» «rabbi-yehudah-b-ilai» p a r ∧ ¬test «rabban-shimon-b-gamliel-(ii)» «rabbi-yehudah-b-ilai» p False r ↔ ¬p ∧ a ∧ r := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (p a : Prop) :
    (test «rabban-shimon-b-gamliel-(ii)» «rabbi-yehudah-b-ilai» p a True ↔ test «rabban-shimon-b-gamliel-(ii)» «rabbi-yehudah-b-ilai» p a False) ↔ (a → p) := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.IndependentTextileWork
