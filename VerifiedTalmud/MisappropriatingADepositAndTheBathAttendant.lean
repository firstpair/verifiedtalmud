import VerifiedTalmud.Catalog
/-! 48a:9–10. Rav Naḥman says in the name of Rabba bar Avuh, who says in the name of Rav, that Rabbi Shimon’s verse includes misappropriating a deposit. אמר ר׳ שמעון in this baraita is taken as Rabbi Shimon bar Yoḥai. The first flag says the payment needs pulling to transfer, the second that it was pulled; the bath attendant needs none, so misuse is immediate there. -/
namespace Talmud.MisappropriatingADepositAndTheBathAttendant
open Catalog

def paragraph9 : List String := ["ותשומת", "יד", "לא", "אהדריה", "קרא", "והתניא", "אמר", "ר'", "שמעון", "מנין", "ליתן", "את", "האמור", "למעלה", "למטה", "דכתיב", "(ויקרא", "ה,", "כד)", "או", "מכל", "אשר", "ישבע", "עליו", "לשקר", "ואמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "רב", "לרבות", "תשומת", "יד", "להישבון", "בהדיא", "מיהא", "לא", "אהדריה", "קרא"]
def paragraph10 : List String := ["מתניתא", "מנלן", "דתניא", "נתנה", "לבלן", "מעל", "ואמר", "רב", "דוקא", "בלן", "הוא", "דלא", "מחסרא", "משיכה", "אבל", "מידי", "אחריתא", "דמחסרא", "משיכה", "לא", "מעל", "עד", "דמשיך"]

def words : List String := paragraph9 ++ paragraph10
abbrev cites (teller source : Person) : Bool := (decide (teller = «rav-nachman-b-yaakov») && decide (source = «rabbah-b-avuha»)) || (decide (teller = «rabbah-b-avuha») && decide (source = «rav»))
abbrev meilah (p : Person) (needsPulling pulled : Bool) : Bool := decide (p = «rav») && (!needsPulling || pulled)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 8).take 1 = ["שמעון"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 26).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 29).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav» then decide ((words.drop 26).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 9 = ["ואמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "רב"]) ∧
    (cites «rav-nachman-b-yaakov» «rabbah-b-avuha» = true ∧ cites «rabbah-b-avuha» «rav» = true ∧ cites «rav» «rav-nachman-b-yaakov» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 51).take 6 = ["דוקא", "בלן", "הוא", "דלא", "מחסרא", "משיכה"]) ∧
    (meilah «rav» a b = true ↔ (a = false ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MisappropriatingADepositAndTheBathAttendant
