import VerifiedTalmud.Catalog
/-! 56a:10–11. The naming example involving Moses and Aaron motivates the utterance reading. The answer requires one name with another. Without that feature even an adequate warning cannot suffice. The second objection independently demands a suitable negative warning. Repairing just one of the two failures leaves the proposal deficient. -/
namespace Talmud.TwoObjectionsToTheUtteranceReading
open Catalog

def paragraph10 : List String := ["אימא", "פרושי", "שמיה", "הוא", "דכתיב", "(במדבר", "א,", "יז)", "ויקח", "משה", "ואהרן", "את", "האנשים", "האלה", "אשר", "נקבו", "בשמות", "ואזהרתיה", "מהכא", "(דברים", "ו,", "יג)", "את", "ה'", "אלהיך", "תירא"]
def paragraph11 : List String := ["חדא", "דבעינא", "שם", "בשם", "וליכא", "ועוד", "הויא", "ליה", "אזהרת", "עשה", "ואזהרת", "עשה", "לא", "שמה", "אזהרה"]

def words : List String := paragraph10 ++ paragraph11
abbrev survives111 (paired negative : Bool) := paired && negative

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 9).take 1 = ["משה"]) else
  if p = «aaron» then decide ((words.drop 10).take 1 = ["ואהרן"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 8).take 9 = ["ויקח", "משה", "ואהרן", "את", "האנשים", "האלה", "אשר", "נקבו", "בשמות"] ∧
     (words.drop 26).take 5 = ["חדא", "דבעינא", "שם", "בשם", "וליכא"]) ∧
    (survives111 false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (p : Bool) :
    (inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 31).take 10 = ["ועוד", "הויא", "ליה", "אזהרת", "עשה", "ואזהרת", "עשה", "לא", "שמה", "אזהרה"]) ∧
    (survives111 p false = false ∧ (survives111 p true = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoObjectionsToTheUtteranceReading
