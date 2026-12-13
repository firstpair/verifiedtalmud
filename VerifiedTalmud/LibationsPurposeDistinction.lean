import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 15a:11-12. The response invokes Rabbi Elazar HaKappar about the nazir after distinguishing the purpose of the recovered person’s offering.
MODEL: Track the ground for exemption from libations by whether a sin remains to be addressed by the offering. A prior cause of the affliction alone is insufficient.
-/
namespace Talmud.LibationsPurposeDistinction
open Catalog

def test (v : Person) (s a : Prop) := v=«rabbi-elazar-hakappar» ∧ (s ∧ ¬a)

theorem criterion (s a : Prop) :
    s ∧ ¬test «rabbi-elazar-hakappar» s a ↔ s ∧ a := by
  simp [test] at * <;> grind

theorem boundary (a : Prop) :
    (test «rabbi-elazar-hakappar» True a ↔ test «rabbi-elazar-hakappar» False a) ↔ a := by
  simp [test] at * <;> grind

end Talmud.LibationsPurposeDistinction
