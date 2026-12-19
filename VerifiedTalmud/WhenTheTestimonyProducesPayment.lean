import VerifiedTalmud.Catalog
/-! 32b:1–4. The decisive single witness is treated as direct. Evidence of warning remains two steps removed. Evidence of seclusion is the middle case where counting an indirect cause of payment matters. The list also mentions Rabbi Abba’s one-witness case. For the suspect parties branch, if only the borrower is disqualified, a further oath by the lender is uncertain. When neither can swear, the obligation returns to the debtor and payment follows. -/
namespace Talmud.WhenTheTestimonyProducesPayment
open Catalog

def paragraph1 : List String := ["ומחלוקת", "בעדי", "סוטה", "בעדי", "סתירה", "מר", "סבר", "דבר", "הגורם", "לממון", "כממון", "דמי", "וחייב", "ומר", "סבר", "לאו", "כממון", "דמי", "ופטור"]
def paragraph2 : List String := ["הכל", "מודים", "בשכנגדו", "חשוד", "על", "השבועה", "הכל", "מודים", "בעד", "אחד", "דר'", "אבא"]
def paragraph3 : List String := ["הכל", "מודים", "בשכנגדו", "חשוד", "על", "השבועה", "דחשיד", "מאן", "אילימא", "דחשיד", "לוה", "דאמר", "ליה", "מלוה", "אי", "אתית", "אסהדת", "לי", "הוה", "משתבענא", "ושקילנא", "ולימא", "ליה", "מי", "יימר", "דמשתבעת"]
def paragraph4 : List String := ["אלא", "כגון", "ששניהן", "חשודין", "דאמר", "מר", "חזרה", "שבועה", "למחויב", "לה", "ומתוך", "שאינו", "יכול", "לישבע", "משלם"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
def context32ap23 : List String := ["גופא", "אמר", "אביי", "הכל", "מודים", "בעד", "סוטה", "והכל", "מודים", "בעדי", "סוטה", "ומחלוקת", "בעדי", "סוטה", "הכל", "מודים", "בעד", "אחד", "והכל", "מודים", "בעד", "שכנגדו", "חשוד", "על", "השבועה"]
def context32ap24 : List String := ["הכל", "מודים", "בעד", "סוטה", "שחייב", "בעד", "טומאה", "דרחמנא", "הימניה", "דכתיב", "(במדבר", "ה,", "יג)", "ועד", "אין", "בה", "כל", "שיש", "בה"]
def context32ap25 : List String := ["והכל", "מודים", "בעדי", "סוטה", "שפטור", "בעדי", "קינוי", "דהוה", "גורם", "דגורם"]
def context32bp2 : List String := ["הכל", "מודים", "בשכנגדו", "חשוד", "על", "השבועה", "הכל", "מודים", "בעד", "אחד", "דר'", "אבא"]
inductive Evidence where
  | act | seclusion | warning
  deriving DecidableEq
def answerable (indirect : Bool) : Evidence → Bool
  | .act => true
  | .seclusion => indirect
  | .warning => false
def inevitable (borrowerSuspect lenderSuspect : Bool) :=
  borrowerSuspect && lenderSuspect
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context32ap23.drop 1).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-abba» then decide ((context32bp2.drop 10).take 2 = ["דר'", "אבא"]) else
  false

theorem textualCase (x : Evidence) :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 2 = ["בעדי", "סתירה"] ∧
     (words.drop 10).take 3 = ["כממון", "דמי", "וחייב"]) ∧
    (((context32ap24.drop 5).take 2 = ["בעד", "טומאה"] ∧ (context32ap25.drop 5).take 5 = ["בעדי", "קינוי", "דהוה", "גורם", "דגורם"]) ∧ (answerable true x ≠ answerable false x ↔ x = .seclusion)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 25).take 6 = ["הכל", "מודים", "בעד", "אחד", "דר'", "אבא"] ∧
     (words.drop 54).take 3 = ["מי", "יימר", "דמשתבעת"] ∧
     (words.drop 58).take 3 = ["כגון", "ששניהן", "חשודין"] ∧
     (words.drop 67).take 5 = ["ומתוך", "שאינו", "יכול", "לישבע", "משלם"]) ∧
    (inevitable b true ≠ inevitable b false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WhenTheTestimonyProducesPayment
