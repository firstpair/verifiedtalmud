import VerifiedTalmud.Catalog
/-! 18a:12–13. The flags record a day on which fasting is barred and a day on which eulogy is barred. Bali has no catalog entry; the Hebrew calls the explainer Rabbi Ḥiyya. The flags record the ruling like Rabbi Yosei and an unattributed mishna that differs. -/
namespace Talmud.HalakhaLikeRabbiYose
open Catalog

def paragraph12 : List String := ["וכן", "אמר", "באלי", "אמר", "רבי", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "הלכה", "כרבי", "יוסי", "א\"ל", "רבי", "חייא", "לבאלי", "אסברא", "לך", "כי", "אמר", "ר'", "יוחנן", "הלכה", "כרבי", "יוסי", "אדלא", "להתענאה"]
def paragraph13 : List String := ["ומי", "אמר", "רבי", "יוחנן", "הכי", "והאמר", "ר'", "יוחנן", "הלכה", "כסתם", "משנה", "ותנן", "אע\"פ", "שאמרו", "מקדימין", "ולא", "מאחרין"]

def words : List String := paragraph12 ++ paragraph13
abbrev followsYose (dayBarsFasting dayBarsEulogy : Bool) := dayBarsFasting && !dayBarsEulogy
abbrev difficulty (ruledLikeYose unattributedMishnaDiffers : Bool) := ruledLikeYose && unattributedMishnaDiffers

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 4).take 4 = ["רבי", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 4 = ["ומי", "אמר", "רבי", "יוחנן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 3 = ["הלכה", "כרבי", "יוסי"]) else
  false

theorem textualCase (f e : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 23).take 5 = ["הלכה", "כרבי", "יוסי", "אדלא", "להתענאה"]) ∧
    (followsYose f e = true ↔ f = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases e <;> decide

theorem consequence (r m : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 36).take 3 = ["הלכה", "כסתם", "משנה"]) ∧
    (difficulty r m = true ↔ r = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases m <;> decide

end Talmud.HalakhaLikeRabbiYose
