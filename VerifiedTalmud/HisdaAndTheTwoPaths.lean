import VerifiedTalmud.Catalog
/-! 60a:12–15. Assume each person took a different path and only one path was impure. With one traveler already impure, both end impure exactly when the second traveler took the impure path. This separates the factual possibilities from the rule of attribution. Keep the travelers distinct. Swapping their paths preserves the ordered pair of resulting statuses exactly if both were impure beforehand. -/
namespace Talmud.HisdaAndTheTwoPaths
open Catalog

def paragraph12 : List String := ["אמר", "רב", "חסדא", "טמא", "וטהור", "שהלכו", "בשני", "שבילין", "אחד", "טהור", "ואחד", "טמא", "באנו", "למחלוקת", "רבי", "ורשב\"ג"]
def paragraph13 : List String := ["מתקיף", "לה", "רב", "אדא", "עד", "כאן", "לא", "קאמר", "רבי", "התם", "אלא", "דתרוייהו", "כי", "הדדי", "נינהו", "הכא", "מאי", "נפקא", "לן", "מינה"]
def paragraph14 : List String := ["ורב", "חסדא", "סוף", "סוף", "איהי", "טבילה", "בעיא"]
def paragraph15 : List String := ["איתמר", "א\"ר", "יוסי", "בר'", "חנינא", "טמא", "וטהור", "ואפילו", "טהור", "ותלוי", "שהלכו", "בשני", "שבילין", "אחד", "טמא", "ואחד", "טהור", "תולה", "טמא", "בתלוי", "וטהור", "בטהור", "לדברי", "הכל"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
def afterWalk (already path : Bool) := already || path

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 15).take 1 = ["ורשב\"ג"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 45).take 3 = ["יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 3).take 5 = ["טמא", "וטהור", "שהלכו", "בשני", "שבילין"] ∧
     (words.drop 8).take 4 = ["אחד", "טהור", "ואחד", "טמא"] ∧
     (words.drop 60).take 5 = ["תולה", "טמא", "בתלוי", "וטהור", "בטהור"]) ∧
    ((afterWalk true a = true ∧ afterWalk false (!a) = true) ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (x y : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 53).take 7 = ["שהלכו", "בשני", "שבילין", "אחד", "טמא", "ואחד", "טהור"] ∧
     (words.drop 38).take 5 = ["סוף", "סוף", "איהי", "טבילה", "בעיא"]) ∧
    ((afterWalk x true,afterWalk y false) = (afterWalk x false,afterWalk y true) ↔ x = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.HisdaAndTheTwoPaths
