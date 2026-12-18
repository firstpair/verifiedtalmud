import VerifiedTalmud.Catalog
/-! 73b:15–17. Fix a full divorce during minority and a childless death after remarriage. In the case conceded to Rabbi Eliezer the return remains incomplete. The pair lists ḥalitza and levirate marriage in that order. Compare returning as an adult with reaching maturity during the renewed marriage. Both routes here allow either option. -/
namespace Talmud.MaturityAfterTheSecondMarriage
open Catalog

def paragraph15 : List String := ["איתיביה", "מודים", "חכמים", "לרבי", "אליעזר", "בקטנה", "שהשיאה", "אביה", "ונתגרשה", "והיא", "יתומה", "בחיי", "האב", "והחזירה", "שחולצת", "ולא", "מתיבמת"]
def paragraph16 : List String := ["מפני", "שגירושיה", "גירושין", "גמורין", "ואין", "חזרתה", "חזרה", "גמורה"]
def paragraph17 : List String := ["במה", "דברים", "אמורים", "שגירשה", "כשהיא", "קטנה", "והחזירה", "כשהיא", "קטנה", "אבל", "גירשה", "כשהיא", "קטנה", "והחזירה", "כשהיא", "גדולה", "או", "שהחזירה", "כשהיא", "קטנה", "וגדלה", "אצלו", "ומת", "או", "חולצת", "או", "מתיבמת"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev options1390 (adultOnReturn maturedLater : Bool) := (true, adultOnReturn || maturedLater)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 2 = ["לרבי", "אליעזר"]) else
  false

theorem textualCase (a m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 3 = ["שחולצת", "ולא", "מתיבמת"] ∧
     (words.drop 17).take 8 = ["מפני", "שגירושיה", "גירושין", "גמורין", "ואין", "חזרתה", "חזרה", "גמורה"]) ∧
    (options1390 a m = (true,false) ↔ a = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 34).take 18 = ["אבל", "גירשה", "כשהיא", "קטנה", "והחזירה", "כשהיא", "גדולה", "או", "שהחזירה", "כשהיא", "קטנה", "וגדלה", "אצלו", "ומת", "או", "חולצת", "או", "מתיבמת"]) ∧
    (options1390 true false = options1390 false true ∧ options1390 false true = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MaturityAfterTheSecondMarriage
