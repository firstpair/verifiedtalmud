import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 3:1:4. The discussion proposes that the House of Shammai could agree with Rabbi Yose on onions without securing agreement on seeds.
MODEL: Use the tannaitic comparison. A flag h selects the proposed school profile rather than Rabbi Yose’s. Variables o and s mean the corresponding practice is usual.
-/
namespace Talmud.OnionAnalogyAsymmetry
open Catalog

def test (v : Person) (h o s : Prop) := v=«rabbi-yose-b-chalafta» ∧ (¬o ∧ (s ↔ ¬h))

theorem criterion (h o : Prop) :
    (test «rabbi-yose-b-chalafta» h o True ∨ test «rabbi-yose-b-chalafta» h o False) ↔ ¬o := by
  simp [test] at * <;> grind

theorem boundary (h k o s t : Prop) (a : test «rabbi-yose-b-chalafta» h o s) (b : test «rabbi-yose-b-chalafta» k o t) :
    (h ↔ k) ↔ (s ↔ t) := by
  simp [test] at * <;> grind

end Talmud.OnionAnalogyAsymmetry
