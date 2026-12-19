import VerifiedTalmud.Catalog
/-! 69a:19–21. Included. No. -/
namespace Talmud.FetusAnimalInAnimal
open Catalog

def paragraph19 : List String := ["חותך", "מעובר", "וכו':", "מנלן", "דכתיב", "(דברים", "יד,", "ו)", "וכל", "בהמה", "מפרסת", "פרסה", "וגו'", "בהמה", "בבהמה", "לרבות", "את", "הולד"]
def paragraph20 : List String := ["אלא", "מעתה", "ימירו", "בו"]
def paragraph21 : List String := ["אלמה", "תנן", "אין", "ממירין", "לא", "אברין", "בעוברין", "ולא", "עוברין", "באברין", "ולא", "אברין", "ועוברין", "בשלמין", "ולא", "שלמין", "בהן"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev substitute5070 : Bool := false

theorem textualCase  :
    ((words.drop 13).take 5 = ["בהמה", "בבהמה", "לרבות", "את", "הולד"]) ∧
    (substitute5070 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 5 = ["אין", "ממירין", "לא", "אברין", "בעוברין"]) ∧
    (substitute5070 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FetusAnimalInAnimal
