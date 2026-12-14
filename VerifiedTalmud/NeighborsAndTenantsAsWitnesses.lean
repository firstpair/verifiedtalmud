import VerifiedTalmud.Catalog
/-! 29a:14–16. The first flag marks knowledge of the occupation day and night, the second an interest in the outcome. Neighbors know both and have no interest. Rava’s witnesses are two who say they rented from the occupant and lived there three years. Rav Yeimar says to Rav Ashi that they are interested: otherwise they would owe rent to the claimant. -/
namespace Talmud.NeighborsAndTenantsAsWitnesses
open Catalog

def paragraph14 : List String := ["אמר", "אביי", "מאן", "מסהיד", "אבתים", "שיבבי", "שיבבי", "מידע", "ידעי", "ביממא", "ובליליא"]
def paragraph15 : List String := ["רבא", "אמר", "כגון", "דאתו", "בי", "תרי", "ואמרי", "אנן", "אגרינן", "מיניה", "ודרינן", "ביה", "תלת", "שנין", "ביממא", "ובליליא"]
def paragraph16 : List String := ["אמר", "ליה", "רב", "יימר", "לרב", "אשי", "הני", "נוגעין", "בעדותן", "הן", "דאי", "לא", "אמרי", "הכי", "אמרינן", "להו", "זילו", "הבו", "ליה", "אגר", "ביתא", "להאי"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev validWitness (knowsDayAndNight interested : Bool) : Bool := knowsDayAndNight && !interested

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "מאן"]) else
  if p = «rava» then decide ((words.drop 11).take 3 = ["רבא", "אמר", "כגון"]) else
  if p = «rav-yeimar» then decide ((words.drop 27).take 4 = ["אמר", "ליה", "רב", "יימר"]) else
  if p = «rav-ashi» then decide ((words.drop 31).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yeimar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 5 = ["שיבבי", "מידע", "ידעי", "ביממא", "ובליליא"]) ∧
    (validWitness true false = true ∧ validWitness false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (k : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yeimar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 33).take 4 = ["הני", "נוגעין", "בעדותן", "הן"]) ∧
    (validWitness k true = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.NeighborsAndTenantsAsWitnesses
