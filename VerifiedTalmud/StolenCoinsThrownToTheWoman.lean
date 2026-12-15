import VerifiedTalmud.Catalog
/-! 52b:1–2. The flags mark that he had arranged the match beforehand and that the robbed owner has despaired. Rav’s “not betrothed” applies when no match was arranged, so she has not forgone the stolen item. The flags mark an arranged match and the owner’s despair. Nobody follows Rabbi Shimon that an ordinary robbery implies the owner’s despair, so the snatched dinars still belong to their owner. Rabbi Shimon in a tannaitic ruling is Rabbi Shimon bar Yoḥai. -/
namespace Talmud.StolenCoinsThrownToTheWoman
open Catalog

def paragraph1 : List String := ["והא", "מתניתין", "דגזל", "דידה", "וקאמר", "רב", "אינה", "מקודשת", "לא", "קשיא", "הא", "דשדיך", "הא", "דלא", "שדיך"]
def paragraph2 : List String := ["ההיא", "איתתא", "דהוה", "קא", "משיא", "כרעא", "במשיכלא", "דמיא", "אתא", "ההוא", "גברא", "חטף", "זוזי", "מחבריה", "ושדא", "לה", "אמר", "לה", "מיקדשת", "לי", "אתא", "ההוא", "גברא", "לקמיה", "דרבא", "אמר", "לית", "דחש", "להא", "דר'", "שמעון", "דאמר", "סתם", "גזילה", "יאוש", "בעלים", "הוי"]

def words : List String := paragraph1 ++ paragraph2
abbrev betrothed (arranged ownerDespaired : Bool) : Bool := arranged || ownerDespaired

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 1 = ["רב"]) else
  if p = «rava» then decide ((words.drop 39).take 1 = ["דרבא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 45).take 1 = ["שמעון"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 5 = ["הא", "דשדיך", "הא", "דלא", "שדיך"]) ∧
    (betrothed true d = true ∧ betrothed false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 41).take 5 = ["לית", "דחש", "להא", "דר'", "שמעון"]) ∧
    (betrothed false false = false ∧ betrothed false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StolenCoinsThrownToTheWoman
