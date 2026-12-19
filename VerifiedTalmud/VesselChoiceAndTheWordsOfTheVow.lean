import VerifiedTalmud.Catalog
/-! 102b:12–14. Compare one vessel with two, in either direction, before any reminder. Designation of these particular tenths removes the independent validity available on a personal undertaking. Hold the initial arrival in two vessels fixed. Only the final presentation varies. The reminder eliminates validity without conformity in this direction. -/
namespace Talmud.VesselChoiceAndTheWordsOfTheVow
open Catalog

def paragraph12 : List String := ["האומר", "הרי", "עלי", "שני", "עשרונות", "להביא", "בכלי", "אחד", "והביא", "בשני", "כלים", "בשני", "כלים", "והביא", "בכלי", "אחד", "מה", "שהביא", "הביא", "וידי", "חובתו", "לא", "יצא"]
def paragraph13 : List String := ["אלו", "בכלי", "אחד", "והביא", "בשני", "כלים", "בשני", "כלים", "והביא", "בכלי", "אחד", "הרי", "אלו", "פסולין"]
def paragraph14 : List String := ["הרי", "עלי", "שני", "עשרונות", "להביא", "בכלי", "אחד", "והביא", "בשני", "כלים", "אמרו", "לו", "בכלי", "אחד", "נדרת", "הקריבן", "בשני", "כלים", "פסולין", "בכלי", "אחד", "כשרין"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
def usable (these reminded promisedPair actualPair : Bool) :=
  promisedPair == actualPair || (!these && !reminded)
def fulfilled (promisedPair actualPair : Bool) := promisedPair == actualPair

theorem textualCase (these promised actual : Bool) :
    ((words.drop 1).take 10 = ["הרי", "עלי", "שני", "עשרונות", "להביא", "בכלי", "אחד", "והביא", "בשני", "כלים"] ∧
     (words.drop 16).take 7 = ["מה", "שהביא", "הביא", "וידי", "חובתו", "לא", "יצא"] ∧
     (words.drop 23).take 14 = ["אלו", "בכלי", "אחד", "והביא", "בשני", "כלים", "בשני", "כלים", "והביא", "בכלי", "אחד", "הרי", "אלו", "פסולין"]) ∧
    ((usable these false promised actual = true ∧ fulfilled promised actual = false) ↔ these = false ∧ promised ≠ actual) := by
  refine ⟨by decide, ?_⟩
  cases these <;> cases promised <;> cases actual <;> decide

theorem consequence (two : Bool) :
    ((words.drop 47).take 12 = ["אמרו", "לו", "בכלי", "אחד", "נדרת", "הקריבן", "בשני", "כלים", "פסולין", "בכלי", "אחד", "כשרין"]) ∧
    (usable false true false two = fulfilled false two ∧ (usable false true false two = true ↔ two = false)) := by
  refine ⟨by decide, ?_⟩
  cases two <;> decide

end Talmud.VesselChoiceAndTheWordsOfTheVow
