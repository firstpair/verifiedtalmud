import VerifiedTalmud.Catalog

namespace Talmud.CheeseNames
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 6:4:1–2.
MODELING: Use the paired milk and kum terms without deciding a modern product equivalent. Compare the explicit outcomes, not the unresolved application to cooked wine. Salted and unsalted cheese constitute the two named varieties. -/

def barred (p : Person) (milkVow milkItem : Prop) :=
  p = «rabbi-yose-b-chalafta» ∧ (milkVow ∨ ¬ milkItem)
def ordinary (milkVow milkItem : Prop) := milkVow ↔ milkItem

theorem extraCase (v i : Prop) :
    (barred «rabbi-yose-b-chalafta» v i ∧ ¬ ordinary v i) ↔ v ∧ ¬ i := by
  simp [barred,ordinary]
  <;> grind

theorem reverseFails :
    barred «rabbi-yose-b-chalafta» True False ∧ ¬ barred «rabbi-yose-b-chalafta» False True := by
  simp [barred]

inductive Salt where | salted | plain
def cheese (p : Person) (s : Salt) :=
  p = «abba-shaul» ∧ (s = .salted ∨ s = .plain)

theorem saltInsensitive (a b : Salt) :
    cheese «abba-shaul» a ∧ (cheese «abba-shaul» a ↔ cheese «abba-shaul» b) := by
  cases a <;> cases b <;> simp [cheese]

end Talmud.CheeseNames
