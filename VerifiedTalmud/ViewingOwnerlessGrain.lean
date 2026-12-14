import VerifiedTalmud.Catalog
/-! 118a:20–21. All agree that viewing ownerless property acquires it; the Rabbis pay the guardian four zuz lest he not hand the grain over wholeheartedly. The flags mark that concern and acquisition by viewing. Rabbi Yosei has no concern that he will not hand it over wholeheartedly, so no payment is made. -/
namespace Talmud.ViewingOwnerlessGrain
open Catalog

def paragraph20 : List String := ["אמר", "רבא", "לא", "דכ\"ע", "הבטה", "בהפקר", "קני", "והכא", "חיישינן", "שמא", "לא", "ימסרם", "יפה", "יפה", "קמיפלגי", "דרבנן", "סברי", "יהבינן", "ליה", "אגרא", "ואי", "לא", "חיישינן", "שמא", "לא", "ימסרם", "יפה", "יפה"]
def paragraph21 : List String := ["רבי", "יוסי", "סבר", "לא", "חיישינן", "שמא", "לא", "ימסרם", "יפה", "יפה", "ומה", "אתה", "אומר", "הכי", "קאמרי", "ליה", "מדבריך", "לדברינו", "דחיישינן", "שמא", "לא", "ימסרם", "יפה", "יפה", "אין", "עומר", "ושתי", "לחם", "באין", "משל", "צבור"]

def words : List String := paragraph20 ++ paragraph21
abbrev paysGuardian (concernedNotWholehearted viewingAcquires : Bool) : Bool := concernedNotWholehearted && viewingAcquires

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 28).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 10 = ["הבטה", "בהפקר", "קני", "והכא", "חיישינן", "שמא", "לא", "ימסרם", "יפה", "יפה"]) ∧
    (paysGuardian true true = true ∧ paysGuardian c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 28).take 10 = ["רבי", "יוסי", "סבר", "לא", "חיישינן", "שמא", "לא", "ימסרם", "יפה", "יפה"]) ∧
    (paysGuardian false v = false ∧ (paysGuardian c v = true ↔ c = true ∧ v = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases v <;> decide

end Talmud.ViewingOwnerlessGrain
