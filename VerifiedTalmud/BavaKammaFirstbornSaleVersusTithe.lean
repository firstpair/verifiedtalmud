import VerifiedTalmud.Catalog
/-! 13a:7. The flag says whether firstborn; sold. Not sold. -/
namespace Talmud.BavaKammaFirstbornSaleVersusTithe
open Catalog

def words : List String := ["כדתניא", "בבכור", "נאמר", "(במדבר", "יח,", "יז)", "לא", "תפדה", "ונמכר", "תם", "חי", "ובעל", "מום", "חי", "ושחוט", "במעשר", "נאמר", "(ויקרא", "כז,", "כ)", "לא", "יגאל", "ואינו", "נמכר", "לא", "חי", "ולא", "שחוט", "לא", "תם", "ולא", "בעל", "מום"]

abbrev sold5405 (firstborn : Bool) : Bool := firstborn

theorem textualCase  :
    ((words.drop 1).take 8 = ["בבכור", "נאמר", "(במדבר", "יח,", "יז)", "לא", "תפדה", "ונמכר"]) ∧
    (sold5405 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 6 = ["ואינו", "נמכר", "לא", "חי", "ולא", "שחוט"]) ∧
    (sold5405 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BavaKammaFirstbornSaleVersusTithe
