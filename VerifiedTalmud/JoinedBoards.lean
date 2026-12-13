import VerifiedTalmud.Catalog

namespace Talmud.JoinedBoards
open Catalog

/- SOURCE: Sukkah 14b:1–4.
MODELING: Compare the two accounts of how boards combine. Shmuel combines sub-four widths to four handbreadths. Rav’s answer instead combines already broad boards at the side to four cubits. Use six handbreadths to a cubit as an explicit convention. -/

def joins (p : Person) (a b : Nat) :=
  (p=«shmuel-(amora)» ∧ a<4 ∧ b<4 ∧ 4≤a+b) ∨ (p=rav ∧ a≥4 ∧ b≥4 ∧ 24≤a+b)

theorem disjoint (a b : Nat) : ¬(joins rav a b ∧ joins «shmuel-(amora)» a b) := by
  have h : rav ≠ «shmuel-(amora)» := by decide
  unfold joins; grind

theorem equalWidth (n : Nat) : (joins «shmuel-(amora)» n n ↔ n=2 ∨ n=3) ∧ (joins rav n n ↔ 12≤n) := by
  have h : rav ≠ «shmuel-(amora)» := by decide
  unfold joins; grind

end Talmud.JoinedBoards
