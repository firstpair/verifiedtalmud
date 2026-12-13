import VerifiedTalmud.Catalog
/-! 23a:1–4. For a response that invokes the earlier refusal, distinguish retaliation, bearing a grudge and neither, coded two, one and zero. Lending removes the retaliatory act while the rebuke remains. Only the combination of giving and omitting the reproach avoids both examples in this simplified comparison. Silence alone does not settle the separate question of inward resentment. -/
namespace Talmud.RavaAndTheSecondRequest
open Catalog

def paragraph1 : List String := ["שאינו", "נוקם", "ונוטר", "כנחש", "אינו", "תלמיד", "חכם", "והכתיב", "(ויקרא", "יט,", "יח)", "לא", "תקום", "ולא", "תטור", "ההוא", "בממון", "הוא", "דכתיב", "דתניא", "איזו", "היא", "נקימה", "ואיזו", "היא", "נטירה", "נקימה", "אמר", "לו", "השאילני", "מגלך", "אמר", "לו", "לאו", "למחר", "אמר", "לו", "הוא", "השאילני", "קרדומך", "אמר", "לו", "איני", "משאילך", "כדרך", "שלא", "השאלתני", "זו", "היא", "נקימה"]
def paragraph2 : List String := ["ואיזו", "היא", "נטירה", "א\"ל", "השאילני", "קרדומך", "אמר", "ליה", "לא", "למחר", "א\"ל", "השאילני", "חלוקך", "אמר", "לו", "הילך", "איני", "כמותך", "שלא", "השאלתני", "זו", "היא", "נטירה"]
def paragraph3 : List String := ["וצערא", "דגופא", "לא", "והא", "תניא", "הנעלבין", "ואינן", "עולבין", "שומעין", "חרפתן", "ואינן", "משיבין", "עושין", "מאהבה", "ושמחין", "ביסורין", "עליהן", "הכתוב", "אומר", "(שופטים", "ה,", "לא)", "ואוהביו", "כצאת", "השמש", "בגבורתו"]
def paragraph4 : List String := ["לעולם", "דנקיט", "ליה", "בליביה", "והאמר", "רבא", "כל", "המעביר", "על", "מדותיו", "מעבירין", "לו", "על", "כל", "פשעיו", "דמפייסו", "ליה", "ומפייס"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
def response (gives reproaches : Bool) : Nat := if !gives then 2 else if reproaches then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 104).take 1 = ["רבא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 42).take 5 = ["איני", "משאילך", "כדרך", "שלא", "השאלתני"] ∧
     (words.drop 65).take 5 = ["הילך", "איני", "כמותך", "שלא", "השאלתני"] ∧
     (words.drop 70).take 3 = ["זו", "היא", "נטירה"]) ∧
    ((response g true = 1 ∧ response (!g) true = 2) ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 81).take 4 = ["שומעין", "חרפתן", "ואינן", "משיבין"] ∧
     (words.drop 105).take 4 = ["כל", "המעביר", "על", "מדותיו"] ∧
     (words.drop 114).take 3 = ["דמפייסו", "ליה", "ומפייס"]) ∧
    (response g r = 0 ↔ g = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

end Talmud.RavaAndTheSecondRequest
