import VerifiedTalmud.Catalog
/-! 18b:1–4. The installation predates division of the property. Under the Rabbis’ rule present harm can impose a duty despite lawful origin. Treat the proposed inference about Rabbi Yosei as a question. Leave the generation of Ravina unspecified. -/
namespace Talmud.PurchasedBoundariesAndTheDutyToWithdraw
open Catalog

def paragraph1 : List String := ["ואי", "דלא", "סמיך", "היכי", "משכחת", "לה", "אמר", "רב", "פפא", "בלוקח"]
def paragraph2 : List String := ["אי", "בלוקח", "מאי", "טעמא", "דרבנן", "ועוד", "מאי", "טעמא", "דרבי", "יוסי", "אפילו", "משרה", "וירקא", "נמי"]
def paragraph3 : List String := ["אמר", "רבינא", "קא", "סברי", "רבנן", "על", "המזיק", "להרחיק", "את", "עצמו"]
def paragraph4 : List String := ["מכלל", "דר'", "יוסי", "סבר", "על", "הניזק", "להרחיק", "את", "עצמו", "אי", "על", "הניזק", "אפי'", "משרה", "וירקא", "נמי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev permittedOrigin (existing purchase : Bool) := existing && purchase
abbrev mustMove (sourceRule causes : Bool) := sourceRule == causes

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 7).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 18).take 2 = ["דרבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 4 = ["אמר", "רב", "פפא", "בלוקח"] ∧
     (words.drop 10).take 5 = ["אי", "בלוקח", "מאי", "טעמא", "דרבנן"]) ∧
    (permittedOrigin true true = true ∧ mustMove true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 24).take 10 = ["אמר", "רבינא", "קא", "סברי", "רבנן", "על", "המזיק", "להרחיק", "את", "עצמו"] ∧
     (words.drop 34).take 9 = ["מכלל", "דר'", "יוסי", "סבר", "על", "הניזק", "להרחיק", "את", "עצמו"]) ∧
    (mustMove true c ≠ mustMove false c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PurchasedBoundariesAndTheDutyToWithdraw
