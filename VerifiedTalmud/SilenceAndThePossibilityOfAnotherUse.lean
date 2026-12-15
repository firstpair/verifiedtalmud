import VerifiedTalmud.Catalog
/-! 66a:1–4. Model the proposed explanation that food can be used later. Distinguish the report’s credibility from an express admission. Even when food cannot be saved for later, the ox might never have been intended for the altar. Compare only these suggested motives for silence. -/
namespace Talmud.SilenceAndThePossibilityOfAnotherUse
open Catalog

def paragraph1 : List String := ["שורך", "נרבע", "והלה", "שותק", "נאמן", "ותנא", "תונא", "ושנעבדה", "בו", "עבירה", "ושהמית", "על", "פי", "עד", "אחד", "או", "ע\"פ", "הבעלים", "נאמן", "האי", "ע\"פ", "עד", "אחד", "היכי", "דמי", "אי", "דקא", "מודו", "בעלים", "היינו", "ע\"פ", "הבעלים", "אלא", "לאו", "דשתיק"]
def paragraph2 : List String := ["וצריכא", "דאי", "אשמעינן", "הך", "קמייתא", "אי", "לאו", "דקים", "ליה", "בנפשיה", "דעבד", "חולין", "בעזרה", "לא", "הוה", "מייתי"]
def paragraph3 : List String := ["אבל", "נטמאו", "טהרותיך", "מימר", "אמרינן", "האי", "דשתיק", "דסבר", "חזי", "ליה", "בימי", "טומאתו"]
def paragraph4 : List String := ["ואי", "אשמעינן", "הא", "משום", "דקא", "מפסיד", "ליה", "בימי", "טהרתו", "אבל", "שורו", "נרבע", "מימר", "אמר", "כל", "השוורים", "לאו", "לגבי", "מזבח", "קיימי", "צריכא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
inductive Reply where | silent | agrees | denies deriving DecidableEq
abbrev alternativeUse (food usableLater intendedForAltar : Bool) := if food then usableLater else !intendedForAltar

theorem textualCase  :
    ((words.drop 0).take 5 = ["שורך", "נרבע", "והלה", "שותק", "נאמן"] ∧
     (words.drop 59).take 4 = ["חזי", "ליה", "בימי", "טומאתו"]) ∧
    (∃ r : Reply, (r = .silent ∧ alternativeUse true true false = true) ∧ r ≠ .agrees) := by
  refine ⟨by decide, ?_⟩
  exact ⟨.silent, ⟨rfl, rfl⟩, by decide⟩

theorem consequence (a : Bool) :
    ((words.drop 77).take 7 = ["כל", "השוורים", "לאו", "לגבי", "מזבח", "קיימי", "צריכא"]) ∧
    (alternativeUse false false a ≠ alternativeUse true false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SilenceAndThePossibilityOfAnotherUse
