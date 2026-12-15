import VerifiedTalmud.Catalog
/-! 76b:1–2. The first flag marks a ship in the public domain, the second that the buyer pulled it. The first baraita requires pulling it, or renting its place. The flags are as before. In the public domain, where pulling cannot acquire, the ship is acquired by passing; in a side alley it must be pulled. -/
namespace Talmud.ShipInTheSideAlley
open Catalog

def paragraph1 : List String := ["עד", "שימשכנה", "או", "עד", "שישכור", "את", "מקומה"]
def paragraph2 : List String := ["לא", "קשיא", "כאן", "ברשות", "הרבים", "כאן", "בסימטא"]

def words : List String := paragraph1 ++ paragraph2
abbrev acquiredByPassing (publicDomain pulled : Bool) : Bool := publicDomain || pulled

theorem textualCase (p : Bool) :
    ((words.drop 0).take 7 = ["עד", "שימשכנה", "או", "עד", "שישכור", "את", "מקומה"]) ∧
    (acquiredByPassing false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 9).take 5 = ["כאן", "ברשות", "הרבים", "כאן", "בסימטא"]) ∧
    (acquiredByPassing true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ShipInTheSideAlley
