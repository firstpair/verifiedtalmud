import VerifiedTalmud.Catalog
/-! 13a:22–23. By giving the money, even without pulling it, so the Jew is exempt from the firstborn. Flags: the buyer is a gentile; the animal was pulled. By the modes the Torah set for them: “to your fellow” means a Jew acquires from a Jew by pulling, so with a gentile, by money. -/
namespace Talmud.GentileBuysWithMoneyAbaye
open Catalog

def paragraph22 : List String := ["אמר", "מר", "ועובד", "כוכבים", "שנתן", "מעות", "לישראל", "בבהמתו", "בדיניהן", "אע\"פ", "שלא", "משך", "קנה", "ופטור", "מן", "הבכורה", "מאי", "בדיניהן", "אילימא", "בדיניהן", "דגופיה", "משום", "דאתי", "בק\"ו", "אם", "גופו", "ישראל", "קני", "ליה", "בכסף", "דכתיב", "(ויקרא", "כה,", "נא)", "מכסף", "מקנתו", "ממונו", "לא", "כ\"ש"]
def paragraph23 : List String := ["ישראל", "מישראל", "יוכיחו", "דגופו", "קני", "בכסף", "ממונו", "במשיכה", "אלא", "אמר", "אביי", "בדיניהם", "שפסקה", "להם", "תורה", "(ויקרא", "כה,", "יד)", "וכי", "תמכרו", "ממכר", "לעמיתך", "לעמיתך", "במשיכה", "הא", "לעובד", "כוכבים", "בכסף"]

def words : List String := paragraph22 ++ paragraph23
abbrev acquiresWithMoney (gentileBuyer pulled : Bool) := gentileBuyer || pulled

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 47).take 3 = ["אלא", "אמר", "אביי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 7 = ["ועובד", "כוכבים", "שנתן", "מעות", "לישראל", "בבהמתו", "בדיניהן"]) ∧
    (acquiresWithMoney true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 47).take 7 = ["אלא", "אמר", "אביי", "בדיניהם", "שפסקה", "להם", "תורה"]) ∧
    (acquiresWithMoney false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.GentileBuysWithMoneyAbaye
