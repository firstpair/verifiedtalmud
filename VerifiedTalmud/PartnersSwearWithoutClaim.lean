import VerifiedTalmud.Catalog
/-! 45a:9–10. The flag says whether divided. No oath. -/
namespace Talmud.PartnersSwearWithoutClaim
open Catalog

def paragraph9 : List String := ["ואלו", "נשבעין", "שלא", "בטענה", "השותפין", "והאריסין", "והאפוטרופין", "והאשה", "הנושאת", "והנותנת", "בתוך", "הבית", "ובן", "הבית", "אמר", "לו", "מה", "אתה", "טועניני", "רצוני", "שתשבע", "לי", "חייב"]
def paragraph10 : List String := ["חלקו", "השותפין", "והאריסין", "אין", "יכול", "להשביעו", "נתגלגל", "לו", "שבועה", "ממקום", "אחר", "מגלגלין", "עליו", "את", "הכל", "והשביעית", "משמטת", "את", "השבועה:"]

def words : List String := paragraph9 ++ paragraph10
abbrev oath4333 (divided : Bool) : Bool := !divided

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואלו", "נשבעין", "שלא", "בטענה", "השותפין"]) ∧
    (oath4333 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 6 = ["חלקו", "השותפין", "והאריסין", "אין", "יכול", "להשביעו"]) ∧
    (oath4333 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartnersSwearWithoutClaim
