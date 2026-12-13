import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 56a:5. Rabbi Yohanan attributes the loss of the House, the burning of the sanctuary and exile to Zechariah’s restraint.
MODEL: Represent a common explanation by three conditional implications, without making it the only possible cause.
-/
namespace Talmud.HumilityAttribution
open Catalog

def test (v w : Person) (r h b e : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-zechariah-b-avkolas» ∧ (r → h) ∧ (r → b) ∧ (r → e)

theorem criterion (r h b e : Prop) (q : test «rabbi-yochanan-b-napacha» «rabbi-zechariah-b-avkolas» r h b e) :
    ¬(h ∧ b ∧ e) → ¬r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-zechariah-b-avkolas»] at * <;> grind

theorem boundary (r : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-zechariah-b-avkolas» r True True True ∧ (test «rabbi-yochanan-b-napacha» «rabbi-zechariah-b-avkolas» r True True False ↔ ¬r) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-zechariah-b-avkolas»] at * <;> grind

end Talmud.HumilityAttribution
