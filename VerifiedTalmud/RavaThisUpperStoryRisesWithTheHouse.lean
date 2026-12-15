import VerifiedTalmud.Catalog
/-! 116b:17–18. First flag: he rented “this” upper story; second: he rented “an upper story” without specifying. A generic rental obliges him to rent the tenant another; “this” story is simply gone. First flag: the landlord said “this upper story, when it goes up you go up with it”; second: the house is rebuilt. Rava: under that clause the tenant returns to the rebuilt story. -/
namespace Talmud.RavaThisUpperStoryRisesWithTheHouse
open Catalog

def paragraph17 : List String := ["ה\"ד", "אי", "דאמר", "עלייה", "זו", "אזדא", "אלא", "דאמר", "ליה", "עלייה", "סתם", "לוגר", "ליה", "אחריתי"]
def paragraph18 : List String := ["אמר", "רבא", "לא", "צריכא", "דא\"ל", "עלייה", "זו", "שאני", "משכיר", "לך", "כי", "סלקא", "סליק", "בהדה", "וכי", "נחית", "חות", "בהדה", "אי", "הכי", "מאי", "למימרא"]

def words : List String := paragraph17 ++ paragraph18
abbrev mustProvide (thisStory generic : Bool) : Bool := generic && !thisStory
abbrev followsHouse (thisClause rebuilt : Bool) : Bool := thisClause && rebuilt

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 1 = ["רבא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 7 = ["דאמר", "ליה", "עלייה", "סתם", "לוגר", "ליה", "אחריתי"]) ∧
    (mustProvide false true = true ∧ mustProvide true g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (t r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 24).take 4 = ["כי", "סלקא", "סליק", "בהדה"]) ∧
    (followsHouse true true = true ∧ followsHouse t false = false ∧ followsHouse false r = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

end Talmud.RavaThisUpperStoryRisesWithTheHouse
