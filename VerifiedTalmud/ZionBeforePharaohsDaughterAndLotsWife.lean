import VerifiedTalmud.Catalog
/-! 70b:6–7. The first flag selects the verse of choosing, the second says the time is after Solomon married Pharaoh’s daughter. Choosing applies before the marriage, provocation after. The first flag says the object is a corpse, the second that it is a pillar of salt. A corpse renders impure, a pillar of salt does not. Lot’s wife and Solomon’s wife, Pharaoh’s daughter, have no catalog entries. -/
namespace Talmud.ZionBeforePharaohsDaughterAndLotsWife
open Catalog

def paragraph6 : List String := ["כתוב", "אחד", "אומר", "(תהלים", "קלב,", "יג)", "כי", "בחר", "ה'", "בציון", "וכתוב", "אחד", "אומר", "(ירמיהו", "לב,", "לא)", "כי", "על", "אפי", "ועל", "חמתי", "היתה", "העיר", "הזאת", "למן", "היום", "אשר", "בנו", "אותה", "עד", "היום", "הזה", "כאן", "קודם", "שנשא", "שלמה", "את", "בת", "פרעה", "כאן", "לאחר", "שנשא", "שלמה", "את", "בת", "פרעה"]
def paragraph7 : List String := ["שלשה", "דברי", "בורות", "אשתו", "של", "לוט", "מהו", "שתטמא", "אמר", "להם", "מת", "מטמא", "ואין", "נציב", "מלח", "מטמא"]

def words : List String := paragraph6 ++ paragraph7
abbrev verseApplies (chosenVerse afterMarriage : Bool) : Bool := chosenVerse != afterMarriage
abbrev impartsImpurity (corpse pillarOfSalt : Bool) : Bool := corpse && !pillarOfSalt

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 35).take 1 = ["שלמה"]) else
  if p = «lot» then decide ((words.drop 51).take 1 = ["לוט"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «king-solomon» = true ∧
     inPassage «lot» = true ∧
     (words.drop 32).take 14 = ["כאן", "קודם", "שנשא", "שלמה", "את", "בת", "פרעה", "כאן", "לאחר", "שנשא", "שלמה", "את", "בת", "פרעה"]) ∧
    (verseApplies a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «king-solomon» = true ∧
     inPassage «lot» = true ∧
     (words.drop 56).take 6 = ["מת", "מטמא", "ואין", "נציב", "מלח", "מטמא"]) ∧
    (impartsImpurity true false = true ∧ impartsImpurity true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZionBeforePharaohsDaughterAndLotsWife
