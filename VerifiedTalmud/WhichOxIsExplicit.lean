import VerifiedTalmud.Catalog
/-! 4a:4, 4a:5–6, 4a:9. In Shmuel’s reading of Maveh as eating, use destructive intent for horn and benefit for tooth. Trampling has neither defining feature in this comparison. The proposal treats Ox as goring. Trampling is included by the general clause, prompting the question why it was not named. Ox now stands for trampling. The explicit cases are forewarned from the outset, excluding goring from that list while retaining it under the general clause. -/
namespace Talmud.WhichOxIsExplicit
open Catalog

def paragraph4 : List String := ["אלא", "פריך", "הכי", "לא", "ראי", "הקרן", "שכוונתו", "להזיק", "כראי", "השן", "שאין", "כוונתו", "להזיק", "ולא", "ראי", "השן", "שיש", "הנאה", "להזיקו", "כראי", "הקרן", "שאין", "הנאה", "להזיקו"]
def paragraph5 : List String := ["ורגל", "מאי", "שייריה", "כשהזיק", "חב", "המזיק", "לאתויי", "רגל"]
def paragraph6 : List String := ["וליתנייה", "בהדיא"]
def paragraph9 : List String := ["וליתנייה", "בהדיא", "במועדין", "מתחילתן", "קמיירי", "בתמין", "ולבסוף", "מועדין", "לא", "קמיירי"]
def context3bp19 : List String := ["ושמואל", "נמי", "הא", "תנא", "ליה", "שור", "אמר", "רב", "יהודה", "תנא", "שור", "לקרנו", "ומבעה", "לשינו", "והכי", "קאמר", "לא", "ראי", "הקרן", "שאין", "הנאה", "להזיקו", "כראי", "השן", "שיש", "הנאה", "להזיקה"]
def context4ap7 : List String := ["אלא", "אמר", "רבא", "תנא", "שור", "לרגלו", "ומבעה", "לשינו", "וה\"ק", "לא", "ראי", "הרגל", "שהזיקה", "מצוי", "כראי", "השן", "שאין", "הזיקה", "מצוי", "ולא", "ראי", "השן", "שיש", "הנאה", "להזיקו", "כראי", "הרגל", "שאין", "הנאה", "להזיקו"]
def context4ap8 : List String := ["וקרן", "מאי", "שייריה", "כשהזיק", "חב", "המזיק", "לאתויי", "קרן"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph9

inductive Mode where
  | horn | tooth | foot
  deriving DecidableEq
def intent (m : Mode) := decide (m = .horn)
def benefit (m : Mode) := decide (m = .tooth)
def named (rava : Bool) : Mode → Bool
  | .tooth => true
  | .foot => rava
  | .horn => !rava

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context3bp19.drop 0).take 2 = ["ושמואל", "נמי"]) else
  if p = «rava» then decide ((context4ap7.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem contrast (m : Mode) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 8 = ["הקרן", "שכוונתו", "להזיק", "כראי", "השן", "שאין", "כוונתו", "להזיק"] ∧
     (words.drop 15).take 9 = ["השן", "שיש", "הנאה", "להזיקו", "כראי", "הקרן", "שאין", "הנאה", "להזיקו"]) ∧
    ((intent m ≠ benefit m ↔ m ≠ .foot)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem firstReading (m : Mode) :
    (inPassage «shmuel-(amora)» = true ∧
     (context3bp19.drop 6).take 6 = ["אמר", "רב", "יהודה", "תנא", "שור", "לקרנו"] ∧
     (words.drop 24).take 3 = ["ורגל", "מאי", "שייריה"] ∧
     (words.drop 32).take 2 = ["וליתנייה", "בהדיא"]) ∧
    ((named false m = false ↔ m = .foot)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem revision (m : Mode) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context4ap8.drop 3).take 5 = ["כשהזיק", "חב", "המזיק", "לאתויי", "קרן"] ∧
     (words.drop 36).take 8 = ["במועדין", "מתחילתן", "קמיירי", "בתמין", "ולבסוף", "מועדין", "לא", "קמיירי"]) ∧
    ((named true m = true ↔ intent m = false) ∧ (named true m = named false m ↔ m = .tooth)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WhichOxIsExplicit
