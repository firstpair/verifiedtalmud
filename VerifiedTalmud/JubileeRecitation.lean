import VerifiedTalmud.Catalog

namespace Talmud.JubileeRecitation
open Catalog

/- SOURCE: Gittin 48a:1–2.
MODELING: Restrict to the Jubilee sale of use rights. Interpret equivalence to title as the disputed basis for the declaration while preserving agreement on bringing. -/

def john (p : Person) (brings : Prop) (recites : Prop) (equivalent : Prop) := p=«rabbi-yochanan-b-napacha» ∧ brings ∧ recites ∧ equivalent

def lakish (p : Person) (brings : Prop) (recites : Prop) (equivalent : Prop) := p=«rabbi-shimon-b-lakish» ∧ brings ∧ ¬recites ∧ ¬equivalent

theorem disagreementOnOnlyOneAct (brings : Prop) (recites : Prop) (equivalent : Prop) : john «rabbi-yochanan-b-napacha» brings recites equivalent ∨ lakish «rabbi-shimon-b-lakish» brings recites equivalent → brings ∧ (recites ↔ equivalent) := by
  unfold john lakish at *
  grind

theorem bringingCannotDecideOwnership (brings : Prop) (recites : Prop) (equivalent : Prop) : brings → john «rabbi-yochanan-b-napacha» brings True True ∧ lakish «rabbi-shimon-b-lakish» brings False False ∧ ¬(john «rabbi-yochanan-b-napacha» brings recites equivalent ∧ lakish «rabbi-shimon-b-lakish» brings recites equivalent) := by
  unfold john lakish at *
  grind

end Talmud.JubileeRecitation
