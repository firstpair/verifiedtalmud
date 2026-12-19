import VerifiedTalmud.Catalog
/-! 93a:10. Three hundred. Yes. -/
namespace Talmud.ThreeHundredThere
open Catalog

def words : List String := ["היו", "שם", "שלש", "מאות", "וכו':"]

abbrev count4515 : Nat := 300

theorem textualCase  :
    ((words.drop 0).take 4 = ["היו", "שם", "שלש", "מאות"]) ∧
    (count4515 = 300) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 1 = ["וכו':"]) ∧
    (count4515 = 300) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeHundredThere
