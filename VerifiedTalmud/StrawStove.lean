import VerifiedTalmud.Catalog

namespace Talmud.StrawStove
open Catalog

/- SOURCE: Shabbat 36b:3–4.
MODELING: Compare Ḥananya’s proposal for leaving food at ben Drosai’s stage on a strong-fuel stove with the stricter preparation test. The name denotes the unqualified tanna in this baraita. -/

def strawStove (p : Person) (cooked : Nat) (threshold : Nat) (swept : Prop) (covered : Prop) := p=«hananyah» ∧ (threshold≤cooked ∧ ¬(swept ∨ covered))

theorem criterion (cooked : Nat) (threshold : Nat) (swept : Prop) (covered : Prop) : ¬strawStove «hananyah» cooked threshold swept covered ∧ strawStove «hananyah» (cooked+1) threshold swept covered ↔ cooked+1=threshold ∧ ¬swept ∧ ¬covered := by
  unfold strawStove at *
  grind

theorem consequence (threshold : Nat) (extra : Nat) : strawStove «hananyah» (threshold+extra) threshold False False := by
  unfold strawStove at *
  grind

end Talmud.StrawStove
