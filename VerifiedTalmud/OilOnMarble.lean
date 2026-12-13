import VerifiedTalmud.Catalog
/-! 8:8:3. Compare oil applied to the person first with oil first put on marble. Hold footwear and other uses outside this two-case comparison. -/
namespace Talmud.OilOnMarble
open Catalog

def allowed (teacher : Option Person) (onBody : Bool) := onBody = true ∨ teacher = some «rabban-shimon-b-gamliel-(ii)»
def outcome (p : Option Person) (direct indirect : Nat) :=
  if p = some «rabban-shimon-b-gamliel-(ii)» then direct + indirect else direct

theorem sequenceRule (b : Bool) :
    allowed (some «rabban-shimon-b-gamliel-(ii)») b ∧ ¬ allowed none b ↔ b = false := by
  cases b <;> unfold allowed <;> decide

theorem recover (d i : Nat) : outcome (some «rabban-shimon-b-gamliel-(ii)») d i - outcome none d i = i := by
  simp [outcome]

theorem chronologyLost (n : Nat) (h : 0 < n) :
    outcome (some «rabban-shimon-b-gamliel-(ii)») 0 n = outcome (some «rabban-shimon-b-gamliel-(ii)») n 0 ∧ outcome none 0 n ≠ outcome none n 0 := by
  simp [outcome]
  omega

end Talmud.OilOnMarble
