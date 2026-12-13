import VerifiedTalmud.Catalog

namespace Talmud.ParallelFamilies
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 14:3:1.
MODELING: Compare the two families of sibling cases where either both brothers or both sisters share the listed disability. Test the stated exemption only in these families. -/

def parallelFamilies (brothers : Nat) (sisters : Nat) (related : Prop) := related ∧ (brothers=2 ∨ sisters=2)

theorem criterion (brothers : Nat) (sisters : Nat) (related : Prop) : parallelFamilies brothers sisters related ↔ parallelFamilies sisters brothers related := by
  unfold parallelFamilies at *
  grind

theorem consequence (related : Prop) : ¬parallelFamilies 1 1 related ∧ (parallelFamilies 2 0 related ↔ related) := by
  unfold parallelFamilies at *
  grind

end Talmud.ParallelFamilies
