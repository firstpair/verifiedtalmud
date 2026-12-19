import VerifiedTalmud.Catalog
/-! 19a:18. For the Rabbis. Not only this but also. -/
namespace Talmud.NotThisButAlsoThat
open Catalog

def words : List String := ["ותרווייהו", "לרבנן", "איצטריך", "ולא", "זו", "אף", "זו", "קתני"]

abbrev needed3879 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["ותרווייהו", "לרבנן", "איצטריך"]) ∧
    (needed3879 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["ולא", "זו", "אף", "זו", "קתני"]) ∧
    (needed3879 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotThisButAlsoThat
