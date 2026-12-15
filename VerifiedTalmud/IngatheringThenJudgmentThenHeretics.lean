import VerifiedTalmud.Catalog
/-! 17b:16–18. Blessing 10 is the ingathering of the exiles; once they are gathered, judgment is done, so justice is blessing 11. The first flag marks that the blessing is for the righteous, the second that converts are included; Leviticus 19:32–33 juxtaposes the elder and the stranger. -/
namespace Talmud.IngatheringThenJudgmentThenHeretics
open Catalog

def paragraph16 : List String := ["ומה", "ראו", "לומר", "קיבוץ", "גליות", "לאחר", "ברכת", "השנים", "דכתיב", "(יחזקאל", "לו,", "ח)", "ואתם", "הרי", "ישראל", "ענפכם", "תתנו", "ופריכם", "תשאו", "לעמי", "ישראל", "כי", "קרבו", "לבוא", "וכיון", "שנתקבצו", "גליות", "נעשה", "דין", "ברשעים", "שנאמר", "(ישעיהו", "א,", "כה)", "ואשיבה", "ידי", "עליך", "ואצרוף", "כבור", "סיגיך", "וכתיב", "(ישעיהו", "א,", "כו)", "ואשיבה", "שופטיך", "כבראשונה"]
def paragraph17 : List String := ["וכיון", "שנעשה", "דין", "מן", "הרשעים", "כלו", "הפושעים", "וכולל", "זדים", "עמהם", "שנאמר", "(ישעיהו", "א,", "כח)", "ושבר", "פושעים", "וחטאים", "יחדיו", "(יכלו)"]
def paragraph18 : List String := ["וכיון", "שכלו", "הפושעים", "מתרוממת", "קרן", "צדיקים", "דכתיב", "(תהלים", "עה,", "יא)", "וכל", "קרני", "רשעים", "אגדע", "תרוממנה", "קרנות", "צדיק", "וכולל", "גירי", "הצדק", "עם", "הצדיקים", "שנאמר", "(ויקרא", "יט,", "לב)", "מפני", "שיבה", "תקום", "והדרת", "פני", "זקן", "וסמיך", "ליה", "וכי", "יגור", "אתכם", "גר"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev order (blessing : Nat) : Nat := blessing + 1
abbrev includes (righteous converts : Bool) : Bool := righteous && converts

theorem textualCase (k : Nat) :
    ((words.drop 24).take 6 = ["וכיון", "שנתקבצו", "גליות", "נעשה", "דין", "ברשעים"]) ∧
    (k = 10 → order k = 11) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

theorem consequence (c : Bool) :
    ((words.drop 83).take 5 = ["וכולל", "גירי", "הצדק", "עם", "הצדיקים"]) ∧
    (includes true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.IngatheringThenJudgmentThenHeretics
