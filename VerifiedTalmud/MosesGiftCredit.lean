import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 89a:3-4. Rabbi Yehoshua ben Levi relates Moses’ refusal to take personal credit and the subsequent naming of Torah after him.
MODEL: Distinguish receipt from credit and from later naming. In this episode refusal of credit leads to naming. Test the literal denial of receipt separately from the humble reply.
-/
namespace Talmud.MosesGiftCredit
open Catalog

def test (v w : Person) (r c n : Prop) := v=«rabbi-yehoshua-b-levi» ∧ w=«moses» ∧ (r ∧ (¬c → n))

theorem criterion (r n : Prop) :
    test «rabbi-yehoshua-b-levi» «moses» r False n ↔ r ∧ n := by
  simp [test,«rabbi-yehoshua-b-levi»,«moses»] at * <;> grind

theorem boundary (r c n : Prop) (h : test «rabbi-yehoshua-b-levi» «moses» r c n) :
    ¬test «rabbi-yehoshua-b-levi» «moses» False c n ∧ (¬n → c) := by
  simp [test,«rabbi-yehoshua-b-levi»,«moses»] at * <;> grind

end Talmud.MosesGiftCredit
