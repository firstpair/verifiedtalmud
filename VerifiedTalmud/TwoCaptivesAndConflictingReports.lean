import VerifiedTalmud.Catalog
/-! 23b:9–10, 23b:11–12. Within the two reported conflicts let true mean favorable testimony. The hypothesis of strategic self-implication is rejected. An outside favorable witness still helps the companion, while the speaker remains bound by her own words. Keep the prior captivity evidence fixed. In either direction of conflict the speaker lacks permission and the companion has a favorable source. The conjunction and disjunction encode just this contrast. -/
namespace Talmud.TwoCaptivesAndConflictingReports
open Catalog

def paragraph9 : List String := ["אני", "וחברתי", "טמאה", "ואמר", "לה", "עד", "אחד", "את", "וחברתך", "טהורה", "איהי", "שויתא", "לנפשה", "חתיכה", "דאיסורא", "חברתא", "משתריא", "אפומא", "דעד", "הא", "תו", "למה", "לי", "היינו", "רישא"]
def paragraph10 : List String := ["מהו", "דתימא", "הני", "תרוייהו", "טהורות", "נינהו", "והאי", "דקאמרה", "הכי", "(שופטים", "טז,", "ל)", "תמות", "נפשי", "עם", "פלשתים", "היא", "דקא", "עבדה", "קמ\"ל"]
def paragraph11 : List String := ["אני", "וחברתי", "טהורה", "ואמר", "לה", "עד", "אחד", "את", "וחברתך", "טמאה", "איהי", "כיון", "דאיכא", "עדים", "לאו", "כל", "כמינה", "חברתה", "משתריא", "אפומא", "דידה", "הא", "תו", "למה", "לי", "היינו", "רישא", "דרישא"]
def paragraph12 : List String := ["מהו", "דתימא", "כי", "מהימנא", "במקום", "דפסלה", "נפשה", "אבל", "במקום", "דמכשרא", "נפשה", "אימא", "לא", "מהימנא", "קא", "משמע", "לן:"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12

def permitsSelf (claim witness : Bool) := claim && witness
def permitsOther (claim witness : Bool) := claim || witness

theorem selfRestriction (w : Bool) :
    ((words.drop 10).take 9 = ["איהי", "שויתא", "לנפשה", "חתיכה", "דאיסורא", "חברתא", "משתריא", "אפומא", "דעד"] ∧
     (words.drop 37).take 8 = ["תמות", "נפשי", "עם", "פלשתים", "היא", "דקא", "עבדה", "קמ\"ל"]) ∧
    (permitsSelf false w = false ∧ permitsOther false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem companion (c : Bool) :
    ((words.drop 55).take 11 = ["איהי", "כיון", "דאיכא", "עדים", "לאו", "כל", "כמינה", "חברתה", "משתריא", "אפומא", "דידה"] ∧
     (words.drop 80).take 10 = ["אבל", "במקום", "דמכשרא", "נפשה", "אימא", "לא", "מהימנא", "קא", "משמע", "לן:"]) ∧
    (permitsSelf c (!c) = false ∧ permitsOther c (!c) = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoCaptivesAndConflictingReports
