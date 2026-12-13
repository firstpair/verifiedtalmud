import VerifiedTalmud.Catalog

namespace Talmud.LevirChoices
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 2:2:1.
MODELING: Limit the comparison to completed levirate marriage preceding the later brother’s birth. Track whether the text offers an active choice of rite for either widow. Exclude the intervening betrothal case. -/

def plans (p : Option Person) (first second : Prop) :=
  if p=some «shimon-bar-yochai» then (first ↔ ¬second) else ¬first ∧ ¬second

theorem possible (a b : Prop) : (plans none a b ∨ plans (some «shimon-bar-yochai») a b) ↔ ¬(a ∧ b) := by
  simp [plans] <;> grind

theorem remaining (b : Prop) : (plans (some «shimon-bar-yochai») False b ↔ ¬plans none False b) ∧ (plans (some «shimon-bar-yochai») False b ↔ b) := by
  simp [plans]

end Talmud.LevirChoices
