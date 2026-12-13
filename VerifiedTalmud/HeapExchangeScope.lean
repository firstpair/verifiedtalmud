import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 4:1:3. Rabbi Yoḥanan excludes heap for heap. Rav’s reported rule includes it alongside the animal exchanges.
MODEL: Assume the other party took possession in an example of one listed kind. Exclude other forms of exchange.
-/
namespace Talmud.HeapExchangeScope
open Catalog

def test (v : Person) (possession heap : Prop) := possession ∧ (v=«rabbi-yochanan-b-napacha» ∧ ¬heap ∨ v=«rav»)

theorem criterion (p h : Prop) :
    test «rav» p h ∧ ¬test «rabbi-yochanan-b-napacha» p h ↔ p ∧ h := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav»] at * <;> grind

theorem boundary (p h : Prop) :
    test «rabbi-yochanan-b-napacha» p h ∨ test «rabbi-yochanan-b-napacha» p (¬h) ↔ test «rav» p h := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav»] at * <;> grind

end Talmud.HeapExchangeScope
