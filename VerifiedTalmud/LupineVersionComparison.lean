import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 46a:18-19. The defense of Rabbi Yohanan invokes the royal-table version of Rav’s rule.
MODEL: Compare exemptions for raw edibility and lack of royal-table use. A separate community restriction defeats an otherwise available exemption. Select the second version by a flag.
-/
namespace Talmud.LupineVersionComparison
open Catalog

def test (v w : Person) (r k c s : Prop) := v=«rav» ∧ w=«rabbi-yochanan-b-napacha» ∧ (¬c ∧ ((s ∧ ¬k) ∨ (¬s ∧ r)))

theorem criterion (r k c : Prop) :
    test «rav» «rabbi-yochanan-b-napacha» r k c True ∧ ¬test «rav» «rabbi-yochanan-b-napacha» r k c False ↔ ¬k ∧ ¬r ∧ ¬c := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (r k : Prop) :
    (test «rav» «rabbi-yochanan-b-napacha» r k False False ↔ test «rav» «rabbi-yochanan-b-napacha» r k False True) ↔ (r ↔ ¬k) := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.LupineVersionComparison
