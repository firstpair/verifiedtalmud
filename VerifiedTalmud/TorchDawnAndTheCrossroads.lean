import VerifiedTalmud.Catalog
/-! 21a:7–8. Order the components as obstacles, threats and uncertainty about the road. Identify the unique stage at which only the question of direction remains. -/
namespace Talmud.TorchDawnAndTheCrossroads
open Catalog

def paragraph7 : List String := ["משל", "לאדם", "שהיה", "מהלך", "באישון", "לילה", "ואפילה", "ומתיירא", "מן", "הקוצים", "ומן", "הפחתים", "ומן", "הברקנים", "ומחיה", "רעה", "ומן", "הליסטין", "ואינו", "יודע", "באיזה", "דרך", "מהלך"]
def paragraph8 : List String := ["נזדמנה", "לו", "אבוקה", "של", "אור", "ניצל", "מן", "הקוצים", "ומן", "הפחתים", "ומן", "הברקנים", "ועדיין", "מתיירא", "מחיה", "רעה", "ומן", "הליסטין", "ואינו", "יודע", "באיזה", "דרך", "מהלך", "כיון", "שעלה", "עמוד", "השחר", "ניצל", "מחיה", "רעה", "ומן", "הליסטין", "ועדיין", "אינו", "יודע", "באיזה", "דרך", "מהלך", "הגיע", "לפרשת", "דרכים", "ניצל", "מכולם"]

def words : List String := paragraph7 ++ paragraph8
inductive Stage where | night | torch | dawn | crossroads deriving DecidableEq
def unresolved : Stage → Bool × Bool × Bool
  | .night => (true,true,true)
  | .torch => (false,true,true)
  | .dawn => (false,false,true)
  | .crossroads => (false,false,false)

theorem textualCase (s : Stage) :
    ((words.drop 23).take 12 = ["נזדמנה", "לו", "אבוקה", "של", "אור", "ניצל", "מן", "הקוצים", "ומן", "הפחתים", "ומן", "הברקנים"] ∧
     (words.drop 35).take 6 = ["ועדיין", "מתיירא", "מחיה", "רעה", "ומן", "הליסטין"]) ∧
    ((unresolved s).1 = false ∧ (unresolved s).2.1 = true ↔ s = .torch) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Stage) :
    ((words.drop 46).take 9 = ["כיון", "שעלה", "עמוד", "השחר", "ניצל", "מחיה", "רעה", "ומן", "הליסטין"] ∧
     (words.drop 61).take 5 = ["הגיע", "לפרשת", "דרכים", "ניצל", "מכולם"]) ∧
    (unresolved s = (false,false,true) ↔ s = .dawn) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TorchDawnAndTheCrossroads
