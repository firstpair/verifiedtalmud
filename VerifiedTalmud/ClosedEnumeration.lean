import VerifiedTalmud.Catalog

namespace Talmud.ClosedEnumeration
open Catalog

/- SOURCE: Chullin 54a:10–11.
MODELING: Only the list-membership argument common to the two replies. Yosef and Pappa identify the households asking, not the respondents. A new observation is distinguished from an enumerated category. No physical mechanism is modeled. -/

def proposed (listed observed : Prop) := listed ∨ observed
def retained (house : Person) (listed : Prop) :=
  (house = «yosef-the-bird-hunter» ∨ house = «pappa-b-abba») ∧ listed

theorem novel (l o : Prop) :
    (proposed l o ∧ ¬retained «yosef-the-bird-hunter» l) ↔ ¬l ∧ o := by
  unfold proposed retained
  grind

theorem twoCases (a b : Prop) :
    (retained «yosef-the-bird-hunter» a ↔ retained «pappa-b-abba» b) ↔ (a ↔ b) := by
  simp [retained]

theorem noSubstitution :
    ¬∃ f : Prop → Prop, ∀ l o, f (proposed l o) ↔ retained «yosef-the-bird-hunter» l := by
  rintro ⟨f,h⟩
  have a := h False True
  have b := h True False
  simp [retained,proposed] at a b
  contradiction

end Talmud.ClosedEnumeration
