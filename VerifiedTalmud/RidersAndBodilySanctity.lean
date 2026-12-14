import VerifiedTalmud.Catalog
/-! 55a:4–5. Count the first rider and the two who followed him. A true flag marks an item with bodily sanctity, such as an animal fit for the altar. -/
namespace Talmud.RidersAndBodilySanctity
open Catalog

def paragraph4 : List String := ["כיצד", "היה", "רוכב", "על", "גבי", "בהמה", "בא", "חבירו", "ורכב", "בא", "חבירו", "ורכב", "כולם", "מעלו", "היה", "שותה", "בכוס", "של", "זהב", "בא", "חבירו", "ושתה", "בא", "חבירו", "ושתה", "כולם", "מעלו", "ההיא", "ר'", "יהודה", "היא", "הא", "ר'", "מאיר"]
def paragraph5 : List String := ["מדרבי", "יהודה", "נשמע", "לרבי", "מאיר", "לאו", "אמר", "רבי", "יהודה", "הקדש", "בשוגג", "מתחלל", "וקדושת", "הגוף", "לא", "מתחלא", "לר\"מ", "נמי", "אע\"ג", "דהקדש", "במזיד", "מתחלל", "קדושת", "הגוף", "לא", "מתחלא", "התם", "לא", "קא", "מכוין", "לאפוקינהו", "לחולין", "הכא", "קא", "מכוין", "לאפוקינהו", "לחולין"]

def words : List String := paragraph4 ++ paragraph5
abbrev desacralized (bodilySanctity : Bool) := !bodilySanctity

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 41).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 37).take 2 = ["לרבי", "מאיר"]) else
  false

theorem textualCase (f l : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 8 = ["בא", "חבירו", "ורכב", "בא", "חבירו", "ורכב", "כולם", "מעלו"]) ∧
    (f = 1 → l = 2 → f + l = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 43).take 7 = ["הקדש", "בשוגג", "מתחלל", "וקדושת", "הגוף", "לא", "מתחלא"]) ∧
    (desacralized b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RidersAndBodilySanctity
