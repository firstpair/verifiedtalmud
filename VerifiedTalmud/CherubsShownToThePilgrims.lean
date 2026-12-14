import VerifiedTalmud.Catalog
/-! 54a:11. The flags mark that the curtain was rolled up and that the cherubs were clinging to each other. Rolling the curtain alone shows nothing. See your love before God like the love of male and female; both conditions are needed. -/
namespace Talmud.CherubsShownToThePilgrims
open Catalog

def words : List String := ["אמר", "רב", "קטינא", "בשעה", "שהיו", "ישראל", "עולין", "לרגל", "מגללין", "להם", "את", "הפרוכת", "ומראין", "להם", "את", "הכרובים", "שהיו", "מעורים", "זה", "בזה", "ואומרים", "להן", "ראו", "חבתכם", "לפני", "המקום", "כחבת", "זכר", "ונקבה"]

abbrev showsLove (curtainRolled cherubsEmbracing : Bool) : Bool := curtainRolled && cherubsEmbracing

def inPassage (p : Person) : Bool :=
  if p = «rav-ketina» then decide ((words.drop 0).take 3 = ["אמר", "רב", "קטינא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-ketina» = true ∧
     (words.drop 8).take 4 = ["מגללין", "להם", "את", "הפרוכת"]) ∧
    (showsLove false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-ketina» = true ∧
     (words.drop 22).take 7 = ["ראו", "חבתכם", "לפני", "המקום", "כחבת", "זכר", "ונקבה"]) ∧
    (showsLove true true = true ∧ showsLove r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CherubsShownToThePilgrims
