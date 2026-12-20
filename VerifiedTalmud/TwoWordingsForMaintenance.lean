import VerifiedTalmud.Catalog
/-! 32a:7, 32a:8–9, 32a:12. In Rav Huna’s proposed reply the list requires two exclusions. A case with only the priestly exclusion is omitted just like one with neither. Hold assignment to upkeep available. Rav Huna’s defense reads both terms as that destination. The subsequent refutation recognizes a distinct effective assignment to priests. Model intervention by the treasurers while their claim is pending, leaving the original designation intact. -/
namespace Talmud.TwoWordingsForMaintenance
open Catalog

def paragraph7 : List String := ["וליתנייה", "גבי", "הנך", "תנא", "דאית", "ביה", "תרתי", "קתני", "דלית", "ביה", "תרתי", "לא", "קתני"]
def paragraph8 : List String := ["תנן", "מקדיש", "אותן", "הקדש", "עילוי", "מאי", "לאו", "הקדש", "עילוי", "לבד\"ה", "ומחרימין", "לחרמי", "כהן"]
def paragraph9 : List String := ["לא", "אידי", "ואידי", "קדשי", "בד\"ה", "ולא", "שנא", "מפיק", "להו", "בלשון", "הקדש", "לבדק", "הבית", "ולא", "שנא", "מפיק", "להו", "בלשון", "חרמי", "לבדק", "הבית"]
def paragraph12 : List String := ["ומי", "אמר", "עולא", "הכי", "והא", "אמר", "עולא", "המתפיס", "עולה", "לבד\"ה", "אין", "בה", "אלא", "עיכוב"]
def context32ap6 : List String := ["אמר", "לך", "רב", "הונא", "כי", "שיירה", "אהדא", "שיירה", "דקדשי", "מזבח", "שהתפיסן", "לבדק", "הבית", "מה", "שעשה", "עשוי", "אבל", "לחרמי", "כהנים", "לא", "עשה", "כלום"]
def context32ap10 : List String := ["והא", "לא", "תני", "הכי", "דתניא", "בברייתא", "הקדש", "עילוי", "קדשי", "בדק", "הבית", "מחרימין", "אותם", "חרמי", "כהנים", "ועוד", "הא", "תניא", "קדשי", "מזבח", "שהקדישו", "לחרמי", "כהנים", "מה", "שעשה", "עשוי", "תיובתא", "דרב", "הונא", "תיובתא"]
def context32bp1 : List String := ["גזברין", "בלבד"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph12

def listCase (noUpkeep noPriests : Bool) := noUpkeep && noPriests
def blocked (treasurer pending : Bool) := treasurer && pending

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context32ap6.drop 0).take 4 = ["אמר", "לך", "רב", "הונא"]) else
  if p = «ulla» then decide ((words.drop 48).take 2 = ["אמר", "עולא"]) else
  false

theorem selectionEffect (x : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 3).take 5 = ["תנא", "דאית", "ביה", "תרתי", "קתני"]) ∧
    (listCase false true = listCase false false ∧ listCase x true = x) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem wordingAndDestination (toPriests upkeepOnly : Bool) :
    (inPassage «rav-huna» = true ∧
     (context32ap10.drop 26).take 4 = ["תיובתא", "דרב", "הונא", "תיובתא"] ∧
     (words.drop 23).take 3 = ["ומחרימין", "לחרמי", "כהן"] ∧
     (words.drop 43).take 4 = ["בלשון", "חרמי", "לבדק", "הבית"]) ∧
    ((toPriests && !upkeepOnly) ≠ toPriests ↔ toPriests = true ∧ upkeepOnly = true) := by
  refine ⟨by decide, ?_⟩
  cases toPriests <;> cases upkeepOnly <;> decide

theorem delayOnly (t : Bool) :
    (inPassage «ulla» = true ∧
     (context32bp1.drop 0).take 2 = ["גזברין", "בלבד"] ∧
     (words.drop 54).take 7 = ["המתפיס", "עולה", "לבד\"ה", "אין", "בה", "אלא", "עיכוב"]) ∧
    (blocked t true ≠ blocked t false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoWordingsForMaintenance
