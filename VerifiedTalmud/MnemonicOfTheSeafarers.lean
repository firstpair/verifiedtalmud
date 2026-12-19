import VerifiedTalmud.Catalog
/-! 73b:9. Like dust. A scorpion bit him. -/
namespace Talmud.MnemonicOfTheSeafarers
open Catalog

def words : List String := ["(סימן", "כעפרא", "דתכילתא", "טרקתיה", "עקרבא", "לסלתיה)"]

abbrev isMnemonic3541 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 2 = ["כעפרא", "דתכילתא"]) ∧
    (isMnemonic3541 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["טרקתיה", "עקרבא"]) ∧
    (isMnemonic3541 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MnemonicOfTheSeafarers
