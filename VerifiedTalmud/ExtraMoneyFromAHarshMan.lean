import VerifiedTalmud.Catalog
/-! 64a:2–3. The flags record that the giver is a harsh man who gives no gifts and that he once robbed the recipient. The flags record that the two had dealt with each other and that a third person robbed the recipient and asked the giver to repay him. -/
namespace Talmud.ExtraMoneyFromAHarshMan
open Catalog

def paragraph2 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "ואי", "איניש", "תקיפא", "הוא", "דלא", "יהיב", "מתנה", "מאי", "א\"ל", "דלמא", "מיגזל", "גזליה", "ואבלע", "ליה", "בחשבון", "דתניא", "הגוזל", "את", "חבירו", "והבליע", "לו", "בחשבון", "יצא"]
def paragraph3 : List String := ["ואי", "איניש", "דאתי", "מעלמא", "דלא", "שקיל", "וטרי", "בהדיה", "מאי", "א\"ל", "דלמא", "איניש", "אחרינא", "גזליה", "וא\"ל", "כי", "יזיף", "פלוני", "פשיטי", "מינך", "אבלע", "ליה", "בחשבון"]

def words : List String := paragraph2 ++ paragraph3
abbrev keepExcess (harsh robbedBefore : Bool) := !harsh || robbedBefore
abbrev explained (dealtWith thirdPartyRobbed : Bool) := dealtWith || thirdPartyRobbed

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 5).take 3 = ["לרב", "אשי", "ואי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 16).take 6 = ["דלמא", "מיגזל", "גזליה", "ואבלע", "ליה", "בחשבון"]) ∧
    (keepExcess true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 40).take 4 = ["דלמא", "איניש", "אחרינא", "גזליה"]) ∧
    (explained false t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ExtraMoneyFromAHarshMan
