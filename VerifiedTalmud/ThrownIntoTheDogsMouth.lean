import VerifiedTalmud.Catalog
/-! 102a:10. Rabba holds the thrower liable when the object comes to rest in the mouth of a dog or a furnace. The first flag is that it came to rest there; the second that he intended it to. Plain Rabba is taken to be Rabba bar Naḥmani. The mishna speaks of one who did not intend the object to land there; here he intended it, so its coming to rest makes him liable. -/
namespace Talmud.ThrownIntoTheDogsMouth
open Catalog

def words : List String := ["אמר", "רבה", "זרק", "ונחה", "בפי", "הכלב", "או", "בפי", "הכבשן", "חייב", "והאנן", "תנן", "קלטה", "אחר", "או", "קלטה", "הכלב", "או", "שנשרפה", "פטור", "התם", "דלא", "מכוין", "הכא", "דקא", "מכוין"]

abbrev liableThrow (landed intended : Bool) := landed && intended

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 2).take 8 = ["זרק", "ונחה", "בפי", "הכלב", "או", "בפי", "הכבשן", "חייב"]) ∧
    (liableThrow true true = true ∧ liableThrow l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 20).take 6 = ["התם", "דלא", "מכוין", "הכא", "דקא", "מכוין"]) ∧
    (liableThrow l true = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ThrownIntoTheDogsMouth
