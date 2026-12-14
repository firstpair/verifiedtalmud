import VerifiedTalmud.Catalog
/-! 5a:8–9. The first flag marks two bringers; the second that they would be believed even to testify that he divorced her. The ruling suits Rava’s reason; for Rabbah’s it is set after people learned the law. The first flag marks that time, the second two bringers. -/
namespace Talmud.TwoBringersOfTheBillOfDivorce
open Catalog

def paragraph8 : List String := ["תא", "שמע", "דבעא", "מיניה", "שמואל", "מרב", "הונא", "שנים", "שהביאו", "גט", "ממדינת", "הים", "צריכין", "שיאמרו", "בפנינו", "נכתב", "ובפנינו", "נחתם", "או", "אין", "צריכין", "אמר", "ליה", "אין", "צריכין", "ומה", "אילו", "יאמרו", "בפנינו", "גרשה", "מי", "לא", "מהימני"]
def paragraph9 : List String := ["לרבא", "ניחא", "לרבה", "קשיא", "הכא", "במאי", "עסקינן", "לאחר", "שלמדו"]

def words : List String := paragraph8 ++ paragraph9
abbrev twoNeedNotSay (twoBringers couldTestifyDivorce : Bool) := twoBringers && couldTestifyDivorce
abbrev fitsRabbah (afterLearned twoBringers : Bool) := afterLearned && twoBringers

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 3 = ["דבעא", "מיניה", "שמואל"]) else
  if p = «rav-huna» then decide ((words.drop 5).take 2 = ["מרב", "הונא"]) else
  if p = «rava» then decide ((words.drop 33).take 2 = ["לרבא", "ניחא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 35).take 2 = ["לרבה", "קשיא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 25).take 8 = ["ומה", "אילו", "יאמרו", "בפנינו", "גרשה", "מי", "לא", "מהימני"]) ∧
    (twoNeedNotSay true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (l : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 37).take 5 = ["הכא", "במאי", "עסקינן", "לאחר", "שלמדו"]) ∧
    (fitsRabbah l true = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TwoBringersOfTheBillOfDivorce
