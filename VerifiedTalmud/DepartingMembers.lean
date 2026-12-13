import VerifiedTalmud.Catalog

namespace Talmud.DepartingMembers
open Catalog

/- SOURCE: Pesachim 99a:2–3.
MODELING: Compare withdrawal subject to an original participant remaining with the broader requirement of a nonempty group. Count qualifying replacements separately before Yohanan’s special interpretation. -/

def departingMembers (p : Person) (old : Nat) (joined : Nat) :=
 (p=«rabbi-yehudah-b-ilai» ∧ (0<old)) ∨ (p=«rabbi-yose-b-chalafta» ∧ (0<old+joined))

theorem contrast (old : Nat) (joined : Nat) : departingMembers «rabbi-yose-b-chalafta» old joined ∧ ¬departingMembers «rabbi-yehudah-b-ilai» old joined ↔ old=0 ∧ 0<joined := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold departingMembers; grind

theorem intersection (old : Nat) (joined : Nat) : departingMembers «rabbi-yehudah-b-ilai» old joined ∧ departingMembers «rabbi-yose-b-chalafta» old joined ↔ 0<old := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold departingMembers; grind

end Talmud.DepartingMembers
