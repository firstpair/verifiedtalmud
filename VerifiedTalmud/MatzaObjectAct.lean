import VerifiedTalmud.Catalog
/-! 13:3:3. DISTINCTION Compare stolen matza with matza carried across domains. Model fulfillment alone, not permission to perform either act. -/
namespace Talmud.MatzaObjectAct
open Catalog

inductive Case where | stolen | carried deriving DecidableEq
def fulfills (p : Person) (c : Case) := p = «rabbi-yose-b-chalafta» ∧ c = .carried
def offenseInObject (c : Case) := c = .stolen

theorem criterion (c : Case) : fulfills «rabbi-yose-b-chalafta» c ↔ ¬offenseInObject c := by
  cases c <;> simp [fulfills,offenseInObject]

theorem distinguish (a b : Case) :
    (¬fulfills «rabbi-yose-b-chalafta» a ∧ fulfills «rabbi-yose-b-chalafta» b) ↔ a = .stolen ∧ b = .carried := by
  cases a <;> cases b <;> simp [fulfills]

end Talmud.MatzaObjectAct
