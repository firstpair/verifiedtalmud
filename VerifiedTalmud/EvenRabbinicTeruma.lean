import VerifiedTalmud.Catalog
/-! 91a:3. From teruma. Even rabbinic. -/
namespace Talmud.EvenRabbinicTeruma
open Catalog

def words : List String := ["בת", "כהן", "מן", "התרומה:", "אפי'", "בתרומה", "דרבנן:"]

abbrev rabbinic4073 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["בת", "כהן", "מן", "התרומה:"]) ∧
    (rabbinic4073 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["אפי'", "בתרומה", "דרבנן:"]) ∧
    (rabbinic4073 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvenRabbinicTeruma
