import VerifiedTalmud.Catalog
/-! 43b:19–24. For Reish Lakish track the place of the word in the clause imposing payment. The occurrence in the ransom provision meets that condition, while the slave clause in the comparison does not. The proposed comparison concerns victims of different ages, strengthening it by contrasting the age of the actor. At 44a a separate distinction about four liabilities undercuts the analogy. The verse still supplies the conclusion. -/
namespace Talmud.RansomWordingAndTheAgeAnalogy
open Catalog

def paragraph19 : List String := ["ולריש", "לקיש", "נמי", "נימא", "מדעבד", "אם", "עבד", "לא", "דריש", "כופר", "אם", "כופר", "נמי", "לא", "דריש"]
def paragraph20 : List String := ["אמרי", "לא", "עבד", "אם", "עבד", "לא", "דריש", "כופר", "אם", "כופר", "דריש"]
def paragraph21 : List String := ["ומאי", "שנא", "עבד", "אם", "עבד", "לא", "כתיב", "במקום", "תשלומין", "כופר", "אם", "כופר", "כתיב", "במקום", "תשלומין"]
def paragraph22 : List String := ["וכן", "בבן", "או", "בבת", "ת\"ר", "(שמות", "כא,", "לא)", "או", "בן", "יגח", "או", "בת", "יגח", "לחייב", "על", "הקטנים", "כגדולים"]
def paragraph23 : List String := ["והלא", "דין", "הוא", "הואיל", "וחייב", "אדם", "באדם", "וחייב", "שור", "באדם", "מה", "כשחייב", "אדם", "באדם", "לא", "שנא", "בין", "קטנים", "לגדולים", "אף", "כשחייב", "שור", "באדם", "לא", "תחלוק", "בו", "בין", "קטנים", "לגדולים"]
def paragraph24 : List String := ["ועוד", "קל", "וחומר", "הוא", "ומה", "אדם", "באדם", "שלא", "עשה", "בו", "קטנים", "כגדולים", "חייב", "בו", "על", "הקטנים", "כגדולים"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
def context43bp19 : List String := ["ולריש", "לקיש", "נמי", "נימא", "מדעבד", "אם", "עבד", "לא", "דריש", "כופר", "אם", "כופר", "נמי", "לא", "דריש"]
def context44ap1 : List String := ["שור", "באדם", "שעשה", "בו", "קטנים", "כגדולים", "אינו", "דין", "שחייב", "על", "הקטנים", "כגדולים"]
def context44ap2 : List String := ["לא", "אם", "אמרת", "אדם", "באדם", "שכן", "חייב", "בארבעה", "דברים", "תאמר", "בשור", "שאינו", "חייב", "בד'", "דברים", "ת\"ל", "(שמות", "כא,", "לא)", "או", "בן", "יגח", "או", "בת", "יגח", "לחייב", "על", "הקטנים", "כגדולים"]
def interpreted (ifWord paymentClause : Bool) := ifWord && paymentClause
def proof (ageInference distinctLiability verse : Bool) := verse || (ageInference && !distinctLiability)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context43bp19.drop 0).take 2 = ["ולריש", "לקיש"]) else
  false

theorem textualCase (present : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 6 = ["נימא", "מדעבד", "אם", "עבד", "לא", "דריש"] ∧
     (words.drop 15).take 11 = ["אמרי", "לא", "עבד", "אם", "עבד", "לא", "דריש", "כופר", "אם", "כופר", "דריש"] ∧
     (words.drop 28).take 13 = ["עבד", "אם", "עבד", "לא", "כתיב", "במקום", "תשלומין", "כופר", "אם", "כופר", "כתיב", "במקום", "תשלומין"]) ∧
    (interpreted present true ≠ interpreted present false ↔ present = true) := by
  refine ⟨by decide, ?_⟩
  cases present <;> decide

theorem consequence (diff : Bool) :
    ((words.drop 49).take 10 = ["או", "בן", "יגח", "או", "בת", "יגח", "לחייב", "על", "הקטנים", "כגדולים"] ∧
     (words.drop 62).take 7 = ["הואיל", "וחייב", "אדם", "באדם", "וחייב", "שור", "באדם"] ∧
     (words.drop 88).take 4 = ["ועוד", "קל", "וחומר", "הוא"] ∧
     (words.drop 95).take 10 = ["שלא", "עשה", "בו", "קטנים", "כגדולים", "חייב", "בו", "על", "הקטנים", "כגדולים"]) ∧
    (((context44ap1.drop 0).take 12 = ["שור", "באדם", "שעשה", "בו", "קטנים", "כגדולים", "אינו", "דין", "שחייב", "על", "הקטנים", "כגדולים"] ∧ (context44ap2.drop 9).take 6 = ["תאמר", "בשור", "שאינו", "חייב", "בד'", "דברים"]) ∧ (proof true diff true ≠ proof true diff false ↔ diff = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases diff <;> decide

end Talmud.RansomWordingAndTheAgeAnalogy
