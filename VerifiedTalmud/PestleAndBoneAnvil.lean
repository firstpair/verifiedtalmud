import VerifiedTalmud.Catalog
/-! 11a:10–11. The dispute is only about a pestle; an anvil for bones may be taken by all. The first flag is that the vessel’s usual use is forbidden on a Festival; the second follows Beit Hillel. To show the strength of Beit Hillel, who permit even a vessel whose use is forbidden. -/
namespace Talmud.PestleAndBoneAnvil
open Catalog

def paragraph10 : List String := ["אמר", "אביי", "מחלוקת", "בעלי", "אבל", "בתברא", "גרמי", "דברי", "הכל", "מותר", "פשיטא", "עלי", "תנן"]
def paragraph11 : List String := ["מהו", "דתימא", "הוא", "הדין", "דאפילו", "תברא", "גרמי", "נמי", "והאי", "דקתני", "עלי", "להודיעך", "כחן", "דבית", "הלל", "דאפילו", "דבר", "שמלאכתו", "לאיסור", "נמי", "שרו", "קמ\"ל"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayTake (forbiddenUse hillelView : Bool) := !forbiddenUse || hillelView

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "מחלוקת"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 6 = ["אבל", "בתברא", "גרמי", "דברי", "הכל", "מותר"]) ∧
    (mayTake false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 24).take 10 = ["להודיעך", "כחן", "דבית", "הלל", "דאפילו", "דבר", "שמלאכתו", "לאיסור", "נמי", "שרו"]) ∧
    (mayTake true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PestleAndBoneAnvil
