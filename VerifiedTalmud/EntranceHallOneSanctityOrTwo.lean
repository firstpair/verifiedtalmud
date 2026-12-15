import VerifiedTalmud.Catalog
/-! 44b:7–8. The Sages do not decree upon a decree, so the Hall and the Sanctuary share one sanctity. The first flag marks a Hall separate from the Sanctuary, the second an area before the altar separate from the Hall. The Hall and the area before the altar share one sanctity, while the Sanctuary and the Hall are two; so no decree upon a decree arises even with two sanctities. -/
namespace Talmud.EntranceHallOneSanctityOrTwo
open Catalog

def paragraph7 : List String := ["אמר", "רבא", "ש\"מ", "קדושת", "אולם", "והיכל", "חדא", "מילתא", "היא", "דאי", "ס\"ד", "שתי", "קדושות", "נינהו", "אולם", "גופיה", "גזירה", "וניקום", "ונגזור", "גזירה", "לגזירה"]
def paragraph8 : List String := ["לא", "אולם", "ובין", "האולם", "ולמזבח", "חדא", "קדושה", "היא", "היכל", "ואולם", "שתי", "קדושות"]

def words : List String := paragraph7 ++ paragraph8
abbrev decreeOnDecree (hallSeparateFromSanctuary areaSeparateFromHall : Bool) : Bool := hallSeparateFromSanctuary && areaSeparateFromHall

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 6 = ["קדושת", "אולם", "והיכל", "חדא", "מילתא", "היא"]) ∧
    (decreeOnDecree false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 29).take 4 = ["היכל", "ואולם", "שתי", "קדושות"]) ∧
    (decreeOnDecree true false = false ∧ decreeOnDecree true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EntranceHallOneSanctityOrTwo
