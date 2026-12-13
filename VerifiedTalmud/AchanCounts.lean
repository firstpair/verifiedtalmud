import VerifiedTalmud.Catalog
/-! 43b:8. TRANSMISSION Compare Hanina’s three and the five transmitted from Elazar son of Shimon. -/
namespace Talmud.AchanCounts
open Catalog

def count (source subject era : Person) :=
  if subject ≠ «achan» then 0 else
  if era = «joshua» then 1 else
  if era = «moses» then (if source = «rabbi-chanina-b-chama» then 2 else 4) else 0

theorem whereDiffers (p : Person) :
    count «rabbi-chanina-b-chama» «achan» p ≠ count «rabbi-elazar-b-shimon» «achan» p ↔ p = «moses» := by
  by_cases a : p = «moses»
  · subst p; decide
  · simp [count,a]

theorem totals :
    count «rabbi-chanina-b-chama» «achan» «moses» + count «rabbi-chanina-b-chama» «achan» «joshua» = 3 ∧
    count «rabbi-elazar-b-shimon» «achan» «moses» + count «rabbi-elazar-b-shimon» «achan» «joshua» = 5 ∧
    count «rabbi-elazar-b-shimon» «achan» «moses» = 2 * count «rabbi-chanina-b-chama» «achan» «moses» := by decide

theorem shared : count «rabbi-chanina-b-chama» «achan» «joshua» = 1 ∧ count «rabbi-elazar-b-shimon» «achan» «joshua» = 1 := by decide

end Talmud.AchanCounts
