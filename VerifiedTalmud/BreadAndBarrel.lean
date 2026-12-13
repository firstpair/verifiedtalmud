import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 76b:7-9. Reish Lakish confines the bread dispute to two mixed temperature and closure cases. Rabbi Yose distinguishes barley.
MODEL: True means prohibited for the nonpriest. Restrict to wheat and barley.
-/
namespace Talmud.BreadAndBarrel
open Catalog

def test (v : Person) (hot openBarrel barley : Prop) := (hot ∧ openBarrel) ∨ ((hot ∨ openBarrel) ∧ (v=«rabbi-meir» ∨ (v=«rabbi-yose-b-chalafta» ∧ barley)))

theorem dispute (h o b : Prop) :
    test «rabbi-meir» h o b ∧ ¬test «rabbi-yehudah-b-ilai» h o b ↔ (h ↔ ¬o) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»]; grind

theorem middle (h o : Prop) :
    (test «rabbi-yose-b-chalafta» h o True ↔ test «rabbi-meir» h o True) ∧ (test «rabbi-yose-b-chalafta» h o False ↔ test «rabbi-yehudah-b-ilai» h o False) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.BreadAndBarrel
