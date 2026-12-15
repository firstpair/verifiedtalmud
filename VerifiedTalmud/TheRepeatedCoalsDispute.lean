import VerifiedTalmud.Catalog
/-! 74b:10–11. Use true for permission and false for prohibition. The text gives opposing views without assigning them to the speakers. Model the text’s association of drawing out with permission. Either speaker assignment still puts exactly one on the side of the conclusion. -/
namespace Talmud.TheRepeatedCoalsDispute
open Catalog

def paragraph10 : List String := ["וכן", "ביעי", "חתכינהו", "ומלחינהו", "אפילו", "לקדרה", "שריין", "תלינהו", "בשפודא", "שריין", "מידב", "דייב", "אחתינהו", "אגומרי", "פליגי", "ביה", "רב", "אחא", "ורבינא", "חד", "אסר", "וחד", "שרי", "מאן", "דאסר", "מצמית", "צמית", "ומאן", "דשרי", "מישאב", "שאיב"]
def paragraph11 : List String := ["וכן", "מיזרקי", "חתכיה", "ומלחיה", "אפילו", "לקדרה", "שרי", "תלייה", "בשפודא", "בית", "השחיטה", "לתתאי", "שרי", "מידב", "דאיב", "אחתיה", "אגומרי", "פליגי", "רב", "אחא", "ורבינא", "חד", "אסר", "וחד", "שרי", "מאן", "דאסר", "מצמית", "צמית", "ומאן", "דשרי", "מישאב", "שאיב", "והלכתא", "מישאב", "שאיב"]

def words : List String := paragraph10 ++ paragraph11
abbrev ruling (draws : Bool) := draws
abbrev splitViews (aha ravina : Bool) := aha ≠ ravina

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 16).take 2 = ["רב", "אחא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 14).take 9 = ["פליגי", "ביה", "רב", "אחא", "ורבינא", "חד", "אסר", "וחד", "שרי"] ∧
     (words.drop 23).take 8 = ["מאן", "דאסר", "מצמית", "צמית", "ומאן", "דשרי", "מישאב", "שאיב"]) ∧
    (splitViews a (!a) ∧ splitViews (!a) a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 48).take 8 = ["פליגי", "רב", "אחא", "ורבינא", "חד", "אסר", "וחד", "שרי"] ∧
     (words.drop 64).take 3 = ["והלכתא", "מישאב", "שאיב"]) ∧
    ((ruling true = a) ≠ (ruling true = !a)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheRepeatedCoalsDispute
