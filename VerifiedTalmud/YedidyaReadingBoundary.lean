import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 117a:1-3. Rabbi Yohanan’s reported group includes Yedidya as one word, but Rav divides it while treating Kesya as one.
MODEL: Compare those two names only. Count written units rather than deciding sanctity by arithmetic. Leave Rav Hisda’s Merhavya open.
-/
namespace Talmud.YedidyaReadingBoundary
open Catalog

def test (v : Person) (k y : Nat) := k=1 ∧ (v=«rabbi-yochanan-b-napacha» ∧ y=1 ∨ v=«rav» ∧ y=2)

theorem criterion (k y a b : Nat) (q : test «rabbi-yochanan-b-napacha» k y) (h : test «rav» a b) :
    a=k ∧ b>y ∧ a+b=k+y+1 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav»] at * <;> grind

theorem boundary (k y : Nat) :
    test «rabbi-yochanan-b-napacha» k y ∨ test «rav» k y ↔ k=1 ∧ 2≤k+y ∧ k+y≤3 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav»] at * <;> grind

end Talmud.YedidyaReadingBoundary
