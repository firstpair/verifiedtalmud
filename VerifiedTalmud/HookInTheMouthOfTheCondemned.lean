import VerifiedTalmud.Catalog
/-! 19a:2–3. The flags mark a human king’s judgment and that the man is condemned. He is muzzled so that he will not curse the king. The flags mark God’s judgment and that the man is condemned. He is silent, and even praises. -/
namespace Talmud.HookInTheMouthOfTheCondemned
open Catalog

def paragraph2 : List String := ["וא\"ר", "ירמיה", "בן", "אלעזר", "בא", "וראה", "שלא", "כמדת", "הקב\"ה", "מדת", "בשר", "ודם", "מדת", "בשר", "ודם", "מתחייב", "אדם", "הריגה", "למלכות", "מטילין", "לו", "חכה", "לתוך", "פיו", "כדי", "שלא", "יקלל", "את", "המלך"]
def paragraph3 : List String := ["מדת", "הקב\"ה", "אדם", "מתחייב", "הריגה", "למקום", "שותק", "שנאמר", "(תהלים", "סה,", "ב)", "לך", "דומיה", "תהלה", "ולא", "עוד", "אלא", "שמשבח", "שנאמר", "תהלה", "ולא", "עוד", "אלא", "שדומה", "לו", "כאילו", "מקריב", "קרבן", "שנאמר", "(תהלים", "סה,", "ב)", "ולך", "ישולם", "נדר"]

def words : List String := paragraph2 ++ paragraph3
abbrev muzzled (earthlyKing condemned : Bool) : Bool := earthlyKing && condemned
abbrev praises (divineJudgment condemned : Bool) : Bool := divineJudgment && condemned

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jeremiah-b-eleazar» then decide ((words.drop 1).take 5 = ["ירמיה", "בן", "אלעזר", "בא", "וראה"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     (words.drop 19).take 5 = ["מטילין", "לו", "חכה", "לתוך", "פיו"]) ∧
    (muzzled true true = true ∧ muzzled k false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (c : Bool) :
    (inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     (words.drop 40).take 3 = ["לך", "דומיה", "תהלה"]) ∧
    (praises true true = true ∧ praises false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.HookInTheMouthOfTheCondemned
