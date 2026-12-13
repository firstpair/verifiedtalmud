import VerifiedTalmud.Catalog
/-! 28b:16–17. RECONSTRUCTION Compare the extension to two additional relatives, leaving the eight fully extended principal categories fixed. -/
namespace Talmud.KinshipBranches
open Catalog

inductive Root where | stepson | brotherInLaw deriving DecidableEq
def extensions (p : Person) (r : Root) :=
  if p = «rabbi-yehudah-b-ilai» ∧ r = .brotherInLaw then 2 else 0

def completeGroups (p : Person) :=
  8 + extensions p .stepson / 2 + extensions p .brotherInLaw / 2

theorem fit (p : Person) (h : p = «rabbi-yehudah-b-ilai» ∨ p = «rabbi-yose-b-chalafta») :
    completeGroups p * 3 = 24 ↔ p = «rabbi-yose-b-chalafta» := by
  rcases h with rfl | rfl <;> decide

theorem onlyDifference (r : Root) :
    extensions «rabbi-yehudah-b-ilai» r ≠ extensions «rabbi-yose-b-chalafta» r ↔ r = .brotherInLaw := by
  cases r <;> decide

end Talmud.KinshipBranches
