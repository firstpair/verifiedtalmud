import VerifiedTalmud.Catalog

namespace Talmud.FestivalExam
open Catalog
set_option autoImplicit false

def policy (p : Person) (e n : Prop) := (p=«rabi» ∧ e) ∨ (p=«rabbi-shimon-b-menasya» ∧ ¬e ∧ ¬n)

theorem both (e n : Prop) : ¬policy «rabi» e n ∧ ¬policy «rabbi-shimon-b-menasya» e n ↔ ¬e ∧ n := by
  have distinct : «rabi» ≠ «rabbi-shimon-b-menasya» := by decide
  unfold policy at *
  grind

theorem unknown (e : Prop) : policy «rabi» e True ∧ policy «rabi» e False ↔ e := by
  have distinct : «rabi» ≠ «rabbi-shimon-b-menasya» := by decide
  unfold policy at *
  grind

end Talmud.FestivalExam
