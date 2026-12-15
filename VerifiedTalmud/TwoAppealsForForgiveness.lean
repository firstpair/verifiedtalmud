import VerifiedTalmud.Catalog
/-! 28a:9–10. Model the immediate response to the personal apology in this narrative. Track the reported sequence without making a general claim about the cause of forgiveness. -/
namespace Talmud.TwoAppealsForForgiveness
open Catalog

def paragraph9 : List String := ["אר\"ג", "הואיל", "והכי", "הוה", "איזיל", "ואפייסיה", "לר'", "יהושע", "כי", "מטא", "לביתיה", "חזינהו", "לאשיתא", "דביתיה", "דמשחרן", "א\"ל", "מכותלי", "ביתך", "אתה", "ניכר", "שפחמי", "אתה", "א\"ל", "אוי", "לו", "לדור", "שאתה", "פרנסו", "שאי", "אתה", "יודע", "בצערן", "של", "ת\"ח", "במה", "הם", "מתפרנסים", "ובמה", "הם", "נזונים"]
def paragraph10 : List String := ["אמר", "לו", "נעניתי", "לך", "מחול", "לי", "לא", "אשגח", "ביה", "עשה", "בשביל", "כבוד", "אבא", "פייס"]

def words : List String := paragraph9 ++ paragraph10
inductive Appeal where | personal | paternal deriving DecidableEq
abbrev response : Appeal → Bool | .personal => false | .paternal => true

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 0).take 1 = ["אר\"ג"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 6).take 2 = ["לר'", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 4).take 2 = ["איזיל", "ואפייסיה"] ∧
     (words.drop 42).take 7 = ["נעניתי", "לך", "מחול", "לי", "לא", "אשגח", "ביה"]) ∧
    (response .personal = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Appeal) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 49).take 5 = ["עשה", "בשביל", "כבוד", "אבא", "פייס"]) ∧
    (response a = true ↔ a = .paternal) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoAppealsForForgiveness
