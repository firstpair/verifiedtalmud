import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 25a:2. Rav permits benefit during disposal of impure terumah and Rav Nahman transmits the textual basis.
MODEL: Model the positive disposal ground on an ordinary day. Exclude the Festival and require benefit within the disposal interval. Use ordered start and end indices.
-/
namespace Talmud.ImpureTerumahBenefit
open Catalog

def test (v w : Person) (f : Prop) (a b t : Nat) := v=«rav» ∧ w=«rav-nachman-b-yaakov» ∧ (¬f ∧ a≤t ∧ t<b)

theorem criterion (a b t : Nat) :
    test «rav» «rav-nachman-b-yaakov» False a b t ∧ ¬test «rav» «rav-nachman-b-yaakov» True a b t ↔ a≤t ∧ t<b := by
  simp [test,«rav»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (f : Prop) (a b t x : Nat) (q : test «rav» «rav-nachman-b-yaakov» f a b t) :
    test «rav» «rav-nachman-b-yaakov» f a b (t+x) ↔ x<b-t := by
  simp [test,«rav»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.ImpureTerumahBenefit
