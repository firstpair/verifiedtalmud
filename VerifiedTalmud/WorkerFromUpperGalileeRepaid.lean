import VerifiedTalmud.Catalog
/-! 127b:2–3. He hired himself out for three years to a homeowner in the south. With any yearly wage w, the sum he asked for on the eve of Yom Kippur is three times w; the wage itself is not stated and is left as a variable. Each donkey load is counted as one: food, drink and delicacies. The passage gives three donkeys, one of each, and the count of the loads is three. -/
namespace Talmud.WorkerFromUpperGalileeRepaid
open Catalog

def paragraph2 : List String := ["ת\"ר", "הדן", "חבירו", "לכף", "זכות", "דנין", "אותו", "לזכות", "ומעשה", "באדם", "אחד", "שירד", "מגליל", "העליון", "ונשכר", "אצל", "בעה\"ב", "אחד", "בדרום", "שלש", "שנים", "ערב", "יוה\"כ", "אמר", "לו", "תן", "לי", "שכרי", "ואלך", "ואזון", "את", "אשתי", "ובני", "אמר", "לו", "אין", "לי", "מעות", "אמר", "לו", "תן", "לי", "פירות", "אמר", "לו", "אין", "לי", "תן", "לי", "קרקע", "אין", "לי", "תן", "לי", "בהמה", "אין", "לי", "תן", "לי", "כרים", "וכסתות", "אין", "לי", "הפשיל", "כליו", "לאחוריו", "והלך", "לביתו", "בפחי", "נפש"]
def paragraph3 : List String := ["לאחר", "הרגל", "נטל", "בעה\"ב", "שכרו", "בידו", "ועמו", "משוי", "ג'", "חמורים", "אחד", "של", "מאכל", "ואחד", "של", "משתה", "ואחד", "של", "מיני", "מגדים", "והלך", "לו", "לביתו", "אחר", "שאכלו", "ושתו", "נתן", "לו", "שכרו"]

def words : List String := paragraph2 ++ paragraph3
abbrev loads (food drink delicacies : Nat) : Nat := food + drink + delicacies
abbrev wagesDue (years yearly : Nat) : Nat := years * yearly

theorem textualCase (w : Nat) :
    ((words.drop 17).take 4 = ["אחד", "בדרום", "שלש", "שנים"]) ∧
    (wagesDue 3 w = w + w + w) := by
  refine ⟨by decide, ?_⟩
  unfold wagesDue
  omega

theorem consequence  :
    ((words.drop 80).take 10 = ["אחד", "של", "מאכל", "ואחד", "של", "משתה", "ואחד", "של", "מיני", "מגדים"]) ∧
    (loads 1 1 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WorkerFromUpperGalileeRepaid
