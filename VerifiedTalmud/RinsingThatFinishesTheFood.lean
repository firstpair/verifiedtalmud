import VerifiedTalmud.Catalog
/-! 39a:1–2. The first field permits soaking after prior cooking. Ordinary rinsing in the second field is allowed for either status. When rinsing completes preparation, the ordinary permission for uncooked food fails. The following question about direct sunshine introduces a separate issue. -/
namespace Talmud.RinsingThatFinishesTheFood
open Catalog

def paragraph1 : List String := ["כל", "שבא", "בחמין", "מלפני", "השבת", "שורין", "אותו", "בחמין", "בשבת", "וכל", "שלא", "בא", "בחמין", "מלפני", "השבת", "מדיחין", "אותו", "בחמין", "בשבת", "חוץ", "מן", "המליח", "ישן", "וקולייס", "האיספנין", "שהדחתן", "זו", "היא", "גמר", "מלאכתן", "ש\"מ:"]
def paragraph2 : List String := ["ולא", "יפקיענה", "בסודרין:", "והא", "דתנן", "נותנין", "תבשיל", "לתוך", "הבור", "בשביל", "שיהא", "שמור", "ואת", "המים", "היפים", "ברעים", "בשביל", "שיצננו", "ואת", "הצונן", "בחמה", "בשביל", "שיחמו", "לימא", "רבי", "יוסי", "היא", "ולא", "רבנן"]

def words : List String := paragraph1 ++ paragraph2
abbrev hot282 (cooked finishes : Bool) := (cooked, cooked || !finishes)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 55).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 9 = ["כל", "שבא", "בחמין", "מלפני", "השבת", "שורין", "אותו", "בחמין", "בשבת"] ∧
     (words.drop 9).take 10 = ["וכל", "שלא", "בא", "בחמין", "מלפני", "השבת", "מדיחין", "אותו", "בחמין", "בשבת"]) ∧
    (hot282 c false = (c,true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 19).take 11 = ["חוץ", "מן", "המליח", "ישן", "וקולייס", "האיספנין", "שהדחתן", "זו", "היא", "גמר", "מלאכתן"]) ∧
    ((hot282 false f).2 = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RinsingThatFinishesTheFood
