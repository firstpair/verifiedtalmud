import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 7:1:4. Yose ben Paxas declines extending his son’s care to impurity for a limb from the living. The two tannaim agree about a paternal bone but disagree on that limb.
MODEL: Treat the case as evidence against the extension only. Hold the requisite bone measure fixed and abstract away the narrative details.
-/
namespace Talmud.PaternalCareCase
open Catalog

def test (v : Person) (bone limb : Prop) := (v=«yose-b-paxas» ∧ ¬limb) ∨ (v=«rabbi-yose-b-chalafta» ∧ bone ∧ ¬limb) ∨ (v=«rabbi-yehudah-b-ilai» ∧ bone ∧ limb)

theorem criterion (b l : Prop) :
    test «yose-b-paxas» b l ∧ (test «rabbi-yose-b-chalafta» b l ∨ test «rabbi-yehudah-b-ilai» b l) ↔ test «rabbi-yose-b-chalafta» b l := by
  simp [test,«yose-b-paxas»,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (b l : Prop) (h : test «yose-b-paxas» b l) :
    ¬test «rabbi-yose-b-chalafta» b l ↔ ¬b := by
  simp [test,«yose-b-paxas»,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.PaternalCareCase
