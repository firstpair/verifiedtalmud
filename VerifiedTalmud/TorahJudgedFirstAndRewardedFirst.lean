import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 40b:11–12. The first flag says the first matter judged is Torah study, the second that the other matter is Torah study. Judgment begins with words of Torah. Just as judgment for study precedes judgment for deeds, the reward for study comes first: “that they might keep His statutes and observe His laws”. -/
namespace Talmud.TorahJudgedFirstAndRewardedFirst
open Catalog

def paragraph11 : List String := ["וכשם", "שהלימוד", "קודם", "למעשה", "כך", "דינו", "קודם", "למעשה", "כדרב", "המנונא", "דאמר", "רב", "המנונא", "אין", "תחילת", "דינו", "של", "אדם", "אלא", "על", "דברי", "תורה", "שנאמר", "(משלי", "יז,", "יד)", "פוטר", "מים", "ראשית", "מדון"]
def paragraph12 : List String := ["וכשם", "שדינו", "קודם", "למעשה", "כך", "שכרו", "קודם", "למעשה", "שנאמר", "(תהלים", "קה,", "מד)", "ויתן", "להם", "ארצות", "גוים", "ועמל", "לאומים", "יירשו", "בעבור", "ישמרו", "חקיו", "ותורותיו", "ינצורו"]

def words : List String := paragraph11 ++ paragraph12
abbrev judgedBefore (firstIsStudy secondIsStudy : Bool) : Bool := firstIsStudy && !secondIsStudy
abbrev rewardedBefore (firstIsStudy secondIsStudy : Bool) : Bool := firstIsStudy && !secondIsStudy


def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((paragraph11.drop 11).take 2 = ["רב", "המנונא"]) else
  false

theorem textualCase  :
    (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (((words.drop 13).take 9 = ["אין", "תחילת", "דינו", "של", "אדם", "אלא", "על", "דברי", "תורה"]) ∧
    (judgedBefore true false = true ∧ judgedBefore false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (((words.drop 34).take 4 = ["כך", "שכרו", "קודם", "למעשה"]) ∧
    (rewardedBefore a b = true ↔ (a = true ∧ b = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TorahJudgedFirstAndRewardedFirst
