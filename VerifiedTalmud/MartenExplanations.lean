import VerifiedTalmud.Catalog
/-! 9b:5–7. OBJECTION Distinguish the considerations in the explanations for concealing leftover bread. Abaye invokes the date, Rava the possibility of observing removal. -/
namespace Talmud.MartenExplanations
open Catalog

def concern (p : Person) (fourteenth seen : Bool) :=
  if p = «abaye» then fourteenth else if p = «rava» then seen else false

theorem difference (f s : Bool) :
    concern «abaye» f s ≠ concern «rava» f s ↔ f ≠ s := by
  cases f <;> cases s <;> decide

theorem dateChange (s : Bool) :
    concern «rava» false s = concern «rava» true s ∧ concern «abaye» false s ≠ concern «abaye» true s := by
  cases s <;> decide

end Talmud.MartenExplanations
