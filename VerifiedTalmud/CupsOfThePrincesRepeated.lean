import VerifiedTalmud.Catalog
/-! 19b:5–7. The first input marks a law drawn from a one-time event, the second counts how often the verse repeats it. The verse is repeated once for each of the twelve princes, so it is repeated more than once. -/
namespace Talmud.CupsOfThePrincesRepeated
open Catalog

def paragraph5 : List String := ["ולא", "יליף", "שמואל", "דורות", "משעה", "והתנן", "כלי", "הלח", "מקדשין", "את", "הלח", "ומדת", "יבש", "מקדשין", "את", "היבש", "ואין", "כלי", "הלח", "מקדשין", "את", "היבש", "ולא", "מדת", "יבש", "מקדשין", "את", "הלח"]
def paragraph6 : List String := ["ואמר", "שמואל", "ל\"ש", "אלא", "מדות", "אבל", "מזרקות", "מקדשין", "דכתיב", "(במדבר", "ז,", "יג)", "שניהם", "מלאים", "סלת"]
def paragraph7 : List String := ["שאני", "התם", "דתנא", "בה", "קרא", "תריסר", "זימנין"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
def learnsForGenerations (oneTimeEvent : Bool) (repetitions : Nat) : Bool := !oneTimeEvent || decide (2 ≤ repetitions)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 3 = ["ולא", "יליף", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 33).take 3 = ["אבל", "מזרקות", "מקדשין"]) ∧
    (learnsForGenerations true 12 = true ∧ learnsForGenerations true 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 43).take 7 = ["שאני", "התם", "דתנא", "בה", "קרא", "תריסר", "זימנין"]) ∧
    (n = 12 → learnsForGenerations true n = true) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

end Talmud.CupsOfThePrincesRepeated
