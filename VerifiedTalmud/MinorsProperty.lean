import VerifiedTalmud.Catalog

namespace Talmud.MinorsProperty
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 5:2:1–2.
MODELING: Follow Yohanan’s report of Yannai for minors’ property and compare the added ketubah exception. Other proposed exceptions are outside this comparison. -/

def covered (r p : Person) (interest marriage extendCase : Prop) := r=«rabbi-yochanan-b-napacha» ∧ p=«rabbi-yannai» ∧ (interest ∨ (marriage ∧ extendCase))

theorem gap (i m : Prop) : covered «rabbi-yochanan-b-napacha» «rabbi-yannai» i m True ∧ ¬covered «rabbi-yochanan-b-napacha» «rabbi-yannai» i m False ↔ m ∧ ¬i := by
  unfold covered at *
  grind

theorem noneCase (i m : Prop) : ¬covered «rabbi-yochanan-b-napacha» «rabbi-yannai» i m True ∧ ¬covered «rabbi-yochanan-b-napacha» «rabbi-yannai» i m False ↔ ¬i ∧ ¬m := by
  unfold covered at *
  grind

end Talmud.MinorsProperty
