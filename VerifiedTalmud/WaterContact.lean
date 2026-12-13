import VerifiedTalmud.Catalog

namespace Talmud.WaterContact
open Catalog

/- SOURCE: Chagigah 19a:16–18.
MODELING: For the second person in a bath initially of exactly forty seah, fix the first person’s feet still touching the water. Compare both versions reported by Rav Nahman from Rabba bar Avuh. The flag high denotes additional rabbinic standards. -/

def pureAgain (via teacher : Person) (later high judah : Prop) :=
  via=«rav-nachman-b-yaakov» ∧ teacher=«rabbah-b-avuha» ∧
  ((later ∧ (high ∨ judah)) ∨ (¬later ∧ high ∧ judah))

theorem disagreement (v h : Prop) :
    (pureAgain «rav-nachman-b-yaakov» «rabbah-b-avuha» v h True ∧
    ¬pureAgain «rav-nachman-b-yaakov» «rabbah-b-avuha» v h False) ↔ (h ↔ ¬v) := by
  unfold pureAgain
  grind

theorem change (h j : Prop) :
    (pureAgain «rav-nachman-b-yaakov» «rabbah-b-avuha» True h j ∧
    ¬pureAgain «rav-nachman-b-yaakov» «rabbah-b-avuha» False h j) ↔
    (h ∧ ¬j) ∨ (j ∧ ¬h) := by
  unfold pureAgain
  grind

theorem invariant (h j : Prop) :
    (∀ v, pureAgain «rav-nachman-b-yaakov» «rabbah-b-avuha» v h j) ↔ h ∧ j := by
  constructor
  · intro a
    simpa [pureAgain] using a False
  · unfold pureAgain
    grind

end Talmud.WaterContact
