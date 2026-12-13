import VerifiedTalmud.Catalog
/-! 141a:18–19. Model the two proposed grounds as alternatives. A prior command can explain the first case even without a general principle. Use only the alternatives posed, before any challenge to the evidence. The additional report requires the general ground within this model. -/
namespace Talmud.JudahCorrectiveCommand
open Catalog

def paragraph18 : List String := ["או", "דלמא", "בעלמא", "סבר", "לאו", "שניתק", "לעשה", "אין", "לוקין", "עליו", "והכא", "היינו", "טעמא", "משום", "דקסבר", "שלח", "מעיקרא", "משמע"]
def paragraph19 : List String := ["תא", "שמע", "גנב", "וגזלן", "ישנן", "בכלל", "מלקות", "דברי", "רבי", "יהודה", "והא", "הכא", "דלאו", "שניתק", "לעשה", "הוא", "דרחמנא", "אמר", "(ויקרא", "יט,", "יג)", "לא", "תגזול", "(ויקרא", "ה,", "כג)", "והשיב", "את", "הגזלה", "שמע", "מינה", "טעמא", "דר'", "יהודה", "משום", "דקסבר", "לאו", "שניתק", "לעשה", "לוקין", "עליו"]

def words : List String := paragraph18 ++ paragraph19
abbrev explains (general prior : Bool) := general = true ∨ prior = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 27).take 1 = ["יהודה"]) else
  false

theorem textualCase (prior : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["או", "דלמא", "בעלמא", "סבר"] ∧
     (words.drop 15).take 3 = ["שלח", "מעיקרא", "משמע"]) ∧
    ((∀ g : Bool, explains g prior → g = true) ↔ prior = false) := by
  refine ⟨by decide, ?_⟩
  cases prior <;> decide

theorem consequence (g p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 5 = ["גנב", "וגזלן", "ישנן", "בכלל", "מלקות"] ∧
     (words.drop 44).take 3 = ["והשיב", "את", "הגזלה"] ∧
     (words.drop 47).take 2 = ["שמע", "מינה"]) ∧
    ((explains g p ∧ explains g false) ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases p <;> decide

end Talmud.JudahCorrectiveCommand
