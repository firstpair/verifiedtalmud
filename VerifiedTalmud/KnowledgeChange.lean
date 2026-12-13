import VerifiedTalmud.Catalog

namespace Talmud.KnowledgeChange
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 11:6:3.
MODELING: Compare what the unintentional element concerns. The two booleans denote awareness of prohibition and of excision respectively. Only classify this element of the dispute. -/

def unaware (p : Person) (law : Prop) (penalty : Prop) :=
 (p=«rabbi-yose-b-chanina» ∧ (¬law)) ∨ (p=«rabbi-yehoshua-b-levi» ∧ (¬penalty))

theorem contrast (law : Prop) (penalty : Prop) : unaware «rabbi-yehoshua-b-levi» law penalty ∧ ¬unaware «rabbi-yose-b-chanina» law penalty ↔ law ∧ ¬penalty := by
  have ne : «rabbi-yose-b-chanina» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold unaware; grind

theorem intersection (law : Prop) (penalty : Prop) : (unaware «rabbi-yose-b-chanina» law penalty ↔ unaware «rabbi-yehoshua-b-levi» law penalty) ↔ (law ↔ penalty) := by
  have ne : «rabbi-yose-b-chanina» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold unaware; grind

end Talmud.KnowledgeChange
