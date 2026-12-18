import VerifiedTalmud.Catalog
/-! 34b:4. By one immersed that day. Two kinds of impure. -/
namespace Talmud.TwoKindsOfImpure
open Catalog

def words : List String := ["מאי", "נפסל", "נפסל", "בטבול", "יום", "אי", "הכי", "היינו", "טמא", "תרי", "גווני", "טמא"]

abbrev kinds3028 : List String := ["impure","immersed today"]

theorem textualCase  :
    ((words.drop 0).take 5 = ["מאי", "נפסל", "נפסל", "בטבול", "יום"]) ∧
    (kinds3028.getLast? = some "immersed today") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["תרי", "גווני", "טמא"]) ∧
    (kinds3028.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoKindsOfImpure
