import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 14a:4. Rav’s insertion between redemption and healing contrasts with Rabbi Yannai’s insertion within a later blessing.
MODEL: Number existing blessings from one. Insert a new slot after seven on Rav’s reading. Inserting within a blessing leaves the ordinal numbers unchanged.
-/
namespace Talmud.FastDayInsertionShift
open Catalog

def test (v : Person) (j k : Nat) := 0<j ∧ ((v=«rav» ∧ k=j+(if j≤7 then 0 else 1)) ∨ v=«rabbi-yannai-b-yishmael» ∧ k=j)

theorem criterion (j k l : Nat) (h : test «rav» j k) (p : test «rabbi-yannai-b-yishmael» j l) :
    (k=l ↔ j≤7) ∧ (k=l+1 ↔ 8≤j) := by
  simp [test,«rav»,«rabbi-yannai-b-yishmael»] at * <;> grind

theorem boundary (j k : Nat) (h : test «rav» j k) :
    k≠8 ∧ (k=9 ↔ j=8) := by
  simp [test,«rav»,«rabbi-yannai-b-yishmael»] at * <;> grind

end Talmud.FastDayInsertionShift
