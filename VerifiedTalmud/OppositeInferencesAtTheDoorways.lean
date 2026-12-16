import VerifiedTalmud.Catalog
/-! 28a:1–2. Both proposed readings restrict impurity to large openings in the reported case. Once the form is lost, even small openings can serve for removal. The rival inference reverses the first prediction for either size. -/
namespace Talmud.OppositeInferencesAtTheDoorways
open Catalog

def paragraph1 : List String := ["וטהרו", "לו", "פתחים", "קטנים", "וקא", "דייקת", "מינה", "טעמא", "דשלדו", "קיימת", "הא", "לאו", "הכי", "טהור"]
def paragraph2 : List String := ["אדרבה", "דוק", "מינה", "להאי", "גיסא", "שלדו", "קיימת", "הוא", "דטהרו", "לו", "פתחים", "קטנים", "הא", "לאו", "הכי", "פתחים", "קטנים", "נמי", "טמאין", "דכל", "חד", "וחד", "חזי", "לאפוקי", "חד", "חד", "אבר"]

def words : List String := paragraph1 ++ paragraph2
abbrev first189 (intact large : Bool) := intact && large
abbrev rival189 (intact large : Bool) := !intact || large

theorem textualCase (l : Bool) :
    ((words.drop 0).take 4 = ["וטהרו", "לו", "פתחים", "קטנים"] ∧
     (words.drop 7).take 3 = ["טעמא", "דשלדו", "קיימת"]) ∧
    (first189 true l = l ∧ rival189 true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    ((words.drop 26).take 7 = ["הא", "לאו", "הכי", "פתחים", "קטנים", "נמי", "טמאין"]) ∧
    (first189 false l = false ∧ rival189 false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.OppositeInferencesAtTheDoorways
