import VerifiedTalmud.Catalog
/-! 69b:1–2. What applies to the community applies to an individual. Circumcise and offer. -/
namespace Talmud.UncircumcisedCommunity
open Catalog

def paragraph1 : List String := ["וכל", "שאילו", "ביחיד", "נדחה", "בציבור", "עבדי", "בטומאה", "וכל", "מילתא", "דאיתא", "בציבור", "איתא", "ביחיד", "וכל", "מילתא", "דליתא", "בציבור", "ליתא", "ביחיד"]
def paragraph2 : List String := ["ערילות", "דאי", "כוליה", "ציבור", "ערלים", "נינהו", "אמרינן", "להו", "קומו", "מהולו", "נפשייכו", "ועבידי", "פסחא", "יחיד", "נמי", "אמרינן", "ליה", "קום", "מהול", "ועביד", "פסחא", "ואי", "לא", "מהיל", "ועביד", "ענוש", "כרת"]

def words : List String := paragraph1 ++ paragraph2
abbrev offerWithout3172 (uncircumcised : Bool) : Bool := !uncircumcised

theorem textualCase  :
    ((words.drop 7).take 6 = ["וכל", "מילתא", "דאיתא", "בציבור", "איתא", "ביחיד"]) ∧
    (offerWithout3172 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 7 = ["אמרינן", "להו", "קומו", "מהולו", "נפשייכו", "ועבידי", "פסחא"]) ∧
    (offerWithout3172 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UncircumcisedCommunity
