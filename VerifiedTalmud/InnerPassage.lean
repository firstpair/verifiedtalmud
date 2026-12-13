import VerifiedTalmud.Catalog
/-! 6:10:3. Two reported applications of Rav’s approach, limited to the two settings in the opening. -/
namespace Talmud.InnerPassage
open Catalog

inductive Location where | upper | inner deriving DecidableEq
inductive Access where | down | outward deriving DecidableEq
def route (reporter teacher : Person) (l : Location) : Option Access :=
  if reporter = «rav-huna» ∧ teacher = «rav» then some (if l = .upper then .down else .outward) else none
theorem recover (l m : Location) : route «rav-huna» «rav» l = route «rav-huna» «rav» m ↔ l = m := by
  cases l <;> cases m <;> decide
theorem paths : route «rav-huna» «rav» .upper = some .down ∧ route «rav-huna» «rav» .inner = some .outward := by decide

end Talmud.InnerPassage
