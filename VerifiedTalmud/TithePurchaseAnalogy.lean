import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 3:6:1. Yehuda distinguishes bought goods from original second tithe by the ability to redeem even pure produce at a distance.
MODEL: Model his reply and the opposing extension to impure purchases, holding eligibility for distant pure original tithe fixed.
-/
namespace Talmud.TithePurchaseAnalogy
open Catalog

def test (v : Person) (extension purchase impure far : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (¬purchase ∧ (impure ∨ far) ∨ extension ∧ purchase ∧ impure)

theorem criterion (p i f : Prop) :
    test «rabbi-yehudah-b-ilai» True p i f ∧ ¬test «rabbi-yehudah-b-ilai» False p i f ↔ p ∧ i := by
  simp [test] at * <;> grind

theorem boundary (p i : Prop) :
    (test «rabbi-yehudah-b-ilai» False p i True ∧ ¬test «rabbi-yehudah-b-ilai» False p i False) ↔ ¬p ∧ ¬i := by
  simp [test] at * <;> grind

end Talmud.TithePurchaseAnalogy
