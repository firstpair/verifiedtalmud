import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 36b:13-14. Rav Pappa and Rav Huna son of Rav Yehoshua explain Rabbi Yehuda’s position by emendation or by distinguishing his interlocutors.
MODEL: Hold testimony present. Let r mark redemption, a the speaker’s personal permission, b the challenge addressed to others and c the Rabbis’ actual decision. Only the dialectical version requires refusal in both cases at the level of the challenge.
-/
namespace Talmud.RansomTestimonySplit
open Catalog

def test (v : Person) (r a b c : Prop) := (r ↔ c) ∧ ((v=«rav-pappa» ∧ a) ∨ (v=«rav-huna-b-r-yehoshua» ∧ a ∧ ¬b))

theorem criterion (r a b c : Prop) (q : test «rav-huna-b-r-yehoshua» r a b c) :
    ((a ↔ c) ↔ r) ∧ ((b ↔ c) ↔ ¬r) := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

theorem boundary (r a b c : Prop) (q : test «rav-pappa» r a b c) :
    test «rav-huna-b-r-yehoshua» r a b c ↔ ¬(a ↔ b) := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

end Talmud.RansomTestimonySplit
