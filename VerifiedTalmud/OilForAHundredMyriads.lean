import VerifiedTalmud.Catalog
/-! 85b:17–18. He wanted more but had no money, so the man of Gush Ḥalav measured more on credit and came along to collect; with nothing paid, the whole extra is owed. The numbers are the extra oil measured and the amount paid. The seller measured oil for a hundred myriads and is a creditor for eighteen myriads more; whatever part of the eighteen is paid, debt and payment together come to eighteen. -/
namespace Talmud.OilForAHundredMyriads
open Catalog

def paragraph17 : List String := ["לאחר", "שאכלו", "ושתו", "מדד", "לו", "שמן", "במאה", "ריבוא", "אמר", "לו", "כלום", "אתה", "צריך", "ליותר", "אמר", "לו", "הן", "אלא", "שאין", "לי", "דמים", "אמר", "לו", "אם", "אתה", "רוצה", "ליקח", "קח", "ואני", "אלך", "עמך", "ואטול", "דמיו", "מדד", "לו", "שמן", "בשמונה", "עשר", "ריבוא", "אמרו", "לא", "הניח", "אותו", "האיש", "לא", "סוס", "ולא", "פרד", "ולא", "גמל", "ולא", "חמור", "בארץ", "ישראל", "שלא", "שכרו"]
def paragraph18 : List String := ["כיון", "שהגיע", "לעירו", "יצאו", "אנשי", "עירו", "לקלסו", "אמר", "להם", "לא", "לי", "קלסוני", "אלא", "לזה", "שבא", "עמי", "שמדד", "לי", "שמן", "במאה", "ריבוא", "והרי", "נושה", "בי", "בשמונה", "עשרה", "ריבוא", "לקיים", "מה", "שנאמר", "(משלי", "יג,", "ז)", "יש", "מתעשר", "ואין", "כל", "מתרושש", "והון", "רב:"]

def words : List String := paragraph17 ++ paragraph18
abbrev oilDebt (extraMeasured paid : Nat) : Nat := extraMeasured - paid

theorem textualCase (e : Nat) :
    ((words.drop 14).take 7 = ["אמר", "לו", "הן", "אלא", "שאין", "לי", "דמים"]) ∧
    (oilDebt e 0 = e) := by
  refine ⟨by decide, ?_⟩
  simp [oilDebt]

theorem consequence (p : Nat) :
    ((words.drop 77).take 6 = ["והרי", "נושה", "בי", "בשמונה", "עשרה", "ריבוא"]) ∧
    (p ≤ 18 → oilDebt 18 p + p = 18) := by
  refine ⟨by decide, ?_⟩
  unfold oilDebt
  omega

end Talmud.OilForAHundredMyriads
