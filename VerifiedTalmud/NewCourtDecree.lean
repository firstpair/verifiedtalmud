import VerifiedTalmud.Catalog
/-! 92a:15–16. A true flag marks a commandment whose neglect carries excision. He reads the “new court” in the days of Jehoshaphat as the place of a new decree. -/
namespace Talmud.NewCourtDecree
open Catalog

def paragraph15 : List String := ["אמרו", "חכמים", "אע\"פ", "שטבול", "יום", "אינו", "נכנס", "זה", "נכנס", "מוטב", "יבא", "עשה", "שיש", "בו", "כרת", "וידחה", "עשה", "שאין", "בו", "כרת"]
def paragraph16 : List String := ["וא\"ר", "יוחנן", "דבר", "תורה", "אפילו", "עשה", "אין", "בו", "שנאמר", "(דברי", "הימים", "ב", "כ,", "ה)", "ויעמד", "יהושפט", "בקהל", "יהודה", "וירושלים", "בבית", "ה'", "לפני", "החצר", "החדשה", "מאי", "חצר", "החדשה", "שחדשו", "בו", "דבר", "ואמרו", "טבול", "יום", "לא", "יכנס", "במחנה", "לויה"]

def words : List String := paragraph15 ++ paragraph16
abbrev prevails (karetA karetB : Bool) := karetA && !karetB
abbrev toraitic (newDecree : Bool) := !newDecree

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 1 = ["יוחנן"]) else
  if p = «yehoshafat» then decide ((words.drop 35).take 1 = ["יהושפט"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yehoshafat» = true ∧
     (words.drop 9).take 11 = ["מוטב", "יבא", "עשה", "שיש", "בו", "כרת", "וידחה", "עשה", "שאין", "בו", "כרת"]) ∧
    (prevails true false = true ∧ prevails false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yehoshafat» = true ∧
     (words.drop 47).take 10 = ["שחדשו", "בו", "דבר", "ואמרו", "טבול", "יום", "לא", "יכנס", "במחנה", "לויה"]) ∧
    (toraitic n = false ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NewCourtDecree
