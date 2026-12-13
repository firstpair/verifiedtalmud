import VerifiedTalmud.Catalog

namespace Talmud.OutsideLamp
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 6:8:1.
MODELING: Restrict to the two lamp positions with the other facts fixed. Record affirmative assignments in the passage, distinguishing Judah’s exemption for the shopkeeper from any further conclusion about another party. -/

def shop (p : Person) (outside festival : Prop) :=
  outside ∧ (p = «rabbi-yehudah-b-ilai» → ¬festival)
def owner (outside : Prop) := ¬outside

theorem disagreement (o f : Prop) :
    (o ∧ ¬shop «rabbi-yehudah-b-ilai» o f) ↔ o ∧ f := by
  unfold shop
  grind

theorem gap (o f : Prop) :
    (¬owner o ∧ ¬shop «rabbi-yehudah-b-ilai» o f) ↔ o ∧ f := by
  unfold owner shop
  grind

theorem position (f : Prop) :
    ((shop «rabbi-yehudah-b-ilai» True f ↔ shop «rabbi-yehudah-b-ilai» False f)
      ∧ (¬ (owner True ↔ owner False))) ↔ f := by
  simp [shop,owner]

end Talmud.OutsideLamp
