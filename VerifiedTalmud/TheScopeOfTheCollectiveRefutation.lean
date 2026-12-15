import VerifiedTalmud.Catalog
/-! 128b:1. Represent only the positions addressed by the closing formula. True marks a surviving position. The fragment does not enumerate the speakers. The force of all distributes over any two sublists covering the positions. -/
namespace Talmud.TheScopeOfTheCollectiveRefutation
open Catalog

def words : List String := ["תיובתא", "דכולהו", "תיובתא"]

abbrev defeated74 (positions : List Bool) := positions.all (fun survives => !survives)

theorem textualCase (xs ys : List Bool) :
    ((words.drop 0).take 3 = ["תיובתא", "דכולהו", "תיובתא"]) ∧
    (defeated74 (xs ++ true :: ys) = false) := by
  refine ⟨by decide, ?_⟩
  simp [defeated74]

theorem consequence (xs ys : List Bool) :
    ((words.drop 1).take 2 = ["דכולהו", "תיובתא"]) ∧
    (defeated74 (xs ++ ys) = true ↔ defeated74 xs = true ∧ defeated74 ys = true) := by
  refine ⟨by decide, ?_⟩
  simp [defeated74]

end Talmud.TheScopeOfTheCollectiveRefutation
