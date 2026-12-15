import VerifiedTalmud.Catalog
/-! 20a:9–10. Term 0 is “clear utterance”, 1 “bond”; kind 1 is an oath, 2 a vow; the flag marks oath language. For Abaye the utterance is an oath and the bond is an association with an oath. The terms are as above. For Rava the verse placed the bond between a vow and an oath: said in vow language it is a vow, in oath language an oath. -/
namespace Talmud.BondBetweenVowAndOath
open Catalog

def paragraph9 : List String := ["אלא", "אמר", "אביי", "מבטא", "שבועה", "מהכא", "(במדבר", "ל,", "ז)", "ואם", "היו", "תהיה", "לאיש", "ונדריה", "עליה", "או", "מבטא", "שפתיה", "אשר", "אסרה", "על", "נפשה", "ואילו", "שבועה", "לא", "קאמר", "במאי", "אסרה", "עצמה", "במבטא"]
def paragraph10 : List String := ["רבא", "אמר", "לעולם", "אימא", "לך", "מיתפיס", "בשבועה", "לאו", "כמוציא", "שבועה", "מפיו", "דמי", "והכי", "קאמר", "מבטא", "שבועה", "איסר", "נמי", "שבועה", "אסריה", "דאיסר", "הטילו", "הכתוב", "בין", "נדר", "לשבועה", "הוציאו", "בלשון", "נדר", "נדר", "בלשון", "שבועה", "שבועה"]

def words : List String := paragraph9 ++ paragraph10
abbrev kind (followsRava : Bool) (term : Nat) (oathLanguage : Bool) : Nat := if term = 0 then 1 else (if followsRava && !oathLanguage then 2 else 1)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אלא", "אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 30).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["אלא", "אמר", "אביי", "מבטא", "שבועה", "מהכא"]) ∧
    (kind false 0 false = 1 ∧ kind false 1 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 56).take 7 = ["הוציאו", "בלשון", "נדר", "נדר", "בלשון", "שבועה", "שבועה"]) ∧
    (kind true 1 false = 2 ∧ kind true 1 true = 1 ∧ kind true 0 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BondBetweenVowAndOath
