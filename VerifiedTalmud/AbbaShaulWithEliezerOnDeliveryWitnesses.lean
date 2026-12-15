import VerifiedTalmud.Catalog
/-! 172b:5. Perhaps Abba Shaul holds with Rabbi Eliezer that the witnesses of delivery make the bill effective. The first flag is that Rabbi Eliezer’s view is followed; the second that there were witnesses to the delivery. Here one should still worry that the document fell and was found by another. The first flag is that the document was lost; the second that it is clearly identified. -/
namespace Talmud.AbbaShaulWithEliezerOnDeliveryWitnesses
open Catalog

def words : List String := ["אמר", "ליה", "אביי", "ודלמא", "אבא", "שאול", "כרבי", "אליעזר", "סבירא", "ליה", "דאמר", "עדי", "מסירה", "כרתי", "אבל", "הכא", "ליחוש", "לנפילה"]

abbrev validByDelivery (eliezer deliveryWitnesses : Bool) : Bool := eliezer && deliveryWitnesses
abbrev fearFall (lostDocument : Bool) (identified : Bool) : Bool := lostDocument && !identified

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «abba-shaul» then decide ((words.drop 4).take 2 = ["אבא", "שאול"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 2 = ["כרבי", "אליעזר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «abba-shaul» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 11 = ["ודלמא", "אבא", "שאול", "כרבי", "אליעזר", "סבירא", "ליה", "דאמר", "עדי", "מסירה", "כרתי"]) ∧
    (validByDelivery true true = true ∧ validByDelivery e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «abba-shaul» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 4 = ["אבל", "הכא", "ליחוש", "לנפילה"]) ∧
    (fearFall true false = true ∧ fearFall f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AbbaShaulWithEliezerOnDeliveryWitnesses
