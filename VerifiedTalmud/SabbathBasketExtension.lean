import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 4:2:5. Rabbi Yohanan limits Rabbi Yehuda’s ruling to a Sabbath basket and the text asks about an equally valued gift.
MODEL: Compare the reported scope with the proposed extension to a friend’s basket if specially guarded. The wider reading remains a question.
-/
namespace Talmud.SabbathBasketExtension
open Catalog

def test (v w : Person) (u s g c : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-yehudah-b-ilai» ∧ (s ∨ (u ∧ g ∧ c))

theorem criterion (s g c : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» True s g c ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» False s g c ↔ ¬s ∧ g ∧ c := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (u s g : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» u s g True ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» u s g False ↔ u ∧ ¬s ∧ g := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.SabbathBasketExtension
