import VerifiedTalmud.Catalog
/-! 14a:20. Count the six specified grounds separately under the case assumptions. One event reaches six only if no listed ground is absent. The genealogy establishing their joint occurrence is a separate question. In the continuation the two exceptions concern additional persons or an expanded set of prohibited objects. Test one new prohibition at a time. Only a bare overlap lacks either route. -/
namespace Talmud.SixGroundsForOneAct
open Catalog

def words : List String := ["מתני׳", "יש", "בא", "ביאה", "אחת", "וחייב", "עליה", "ו'", "חטאות", "כיצד", "הבא", "על", "בתו", "חייב", "עליה", "משום", "בתו", "ואחותו", "אשת", "אחיו", "ואשת", "אחי", "אביו", "ואשת", "איש", "ונדה:", "גמ׳"]
def context14bp1 : List String := ["והא", "לית", "ליה", "לרבי", "מאיר", "איסור", "חל", "על", "איסור", "נהי", "דאיסור", "חל", "על", "איסור", "לית", "ליה", "איסור", "מוסיף", "ואיסור", "כולל", "אית", "ליה"]


def count (daughter sister brothersWife unclesWife married menstruant : Bool) :=
  daughter.toNat + sister.toNat + brothersWife.toNat +
  unclesWife.toNat + married.toNat + menstruant.toNat
def admitted (widerPersons widerObjects : Bool) := widerPersons || widerObjects

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context14bp1.drop 3).take 2 = ["לרבי", "מאיר"]) else
  false

theorem addition (a b c d e f : Bool) :
    ((words.drop 1).take 8 = ["יש", "בא", "ביאה", "אחת", "וחייב", "עליה", "ו'", "חטאות"] ∧
     (words.drop 15).take 11 = ["משום", "בתו", "ואחותו", "אשת", "אחיו", "ואשת", "אחי", "אביו", "ואשת", "איש", "ונדה:"]) ∧
    (count a b c d e f = 6 ↔ a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem stacking (p o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (context14bp1.drop 16).take 6 = ["איסור", "מוסיף", "ואיסור", "כולל", "אית", "ליה"] ∧
     (words.drop 9).take 6 = ["כיצד", "הבא", "על", "בתו", "חייב", "עליה"]) ∧
    (admitted p o = false ↔ p = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases o <;> decide

end Talmud.SixGroundsForOneAct
