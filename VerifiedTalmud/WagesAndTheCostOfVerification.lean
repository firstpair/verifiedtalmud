import VerifiedTalmud.Catalog
/-! 45a:15–17. In Rav Naḥman’s report from Shmuel the worker swears. Given that each side needs the other, the explanation turns on memory for payment. The ensuing answer distinguishes the price originally fixed. Require reassurance, avoid procuring witnesses for every payment and preserve payment on credit. Compare only the four proposed procedures. -/
namespace Talmud.WagesAndTheCostOfVerification
open Catalog

def paragraph15 : List String := ["אדרבה", "שכיר", "ניחא", "ליה", "דלשתבע", "בעל", "הבית", "ונפקע", "כי", "היכי", "דליגריה", "בעל", "הבית", "בעה\"ב", "על", "כורחיה", "אגר", "שכיר", "נמי", "על", "כורחיה", "מיתגר", "אלא", "בעה\"ב", "טרוד", "בפועליו", "הוא"]
def paragraph16 : List String := ["וליתב", "ליה", "בלא", "שבועה"]
def paragraph17 : List String := ["כדי", "להפיס", "דעתו", "של", "בעה\"ב", "וליתב", "ליה", "בעדים", "טריחא", "ליה", "מילתא", "וליתב", "ליה", "מעיקרא", "שניהן", "רוצין", "בהקפה"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
def context45ap14 : List String := ["אלא", "אמר", "רב", "נחמן", "אמר", "שמואל", "תקנות", "קבועות", "שנו", "כאן", "עקרוה", "רבנן", "לשבועה", "מבעל", "הבית", "ושדיוה", "אשכיר", "משום", "כדי", "חייו", "משום", "כדי", "חייו", "דשכיר", "קנסינן", "ליה", "לבעל", "הבית", "בעל", "הבית", "גופיה", "ניחא", "ליה", "דמשתבע", "שכיר", "ושקיל", "כי", "היכי", "דאיתגרון", "ליה", "פועלין"]
def context45bp1 : List String := ["אי", "הכי", "אפילו", "קצץ", "נמי", "אלמה", "תניא", "אומן", "אומר", "שתים", "קצצת", "לי", "והלה", "אומר", "לא", "קצצתי", "לך", "אלא", "אחת", "המוציא", "מחבירו", "עליו", "הראיה", "קציצה", "ודאי", "מידכר", "דכיר", "ליה"]
def relyWorker (preoccupied fixedAmount : Bool) := preoccupied && !fixedAmount
inductive Policy where
  | none | oath | witness | advance
  deriving DecidableEq
def viable (comfort burden credit : Bool) : Policy → Bool
  | .none => !comfort
  | .oath => true
  | .witness => !burden
  | .advance => !credit
def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context45ap14.drop 1).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((context45ap14.drop 4).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (busy : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 7 = ["שכיר", "ניחא", "ליה", "דלשתבע", "בעל", "הבית", "ונפקע"] ∧
     (words.drop 17).take 5 = ["שכיר", "נמי", "על", "כורחיה", "מיתגר"] ∧
     (words.drop 22).take 5 = ["אלא", "בעה\"ב", "טרוד", "בפועליו", "הוא"]) ∧
    (((context45ap14.drop 10).take 7 = ["עקרוה", "רבנן", "לשבועה", "מבעל", "הבית", "ושדיוה", "אשכיר"] ∧ (context45bp1.drop 23).take 5 = ["קציצה", "ודאי", "מידכר", "דכיר", "ליה"]) ∧ (relyWorker busy false ≠ relyWorker busy true ↔ busy = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases busy <;> decide

theorem consequence (p : Policy) :
    ((words.drop 27).take 4 = ["וליתב", "ליה", "בלא", "שבועה"] ∧
     (words.drop 31).take 5 = ["כדי", "להפיס", "דעתו", "של", "בעה\"ב"] ∧
     (words.drop 39).take 3 = ["טריחא", "ליה", "מילתא"] ∧
     (words.drop 45).take 3 = ["שניהן", "רוצין", "בהקפה"]) ∧
    (viable true true true p = true ↔ p = .oath) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WagesAndTheCostOfVerification
