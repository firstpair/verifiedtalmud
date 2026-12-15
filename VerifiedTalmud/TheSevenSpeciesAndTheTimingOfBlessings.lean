import VerifiedTalmud.Catalog
/-! 35a:15–17. Hold enjoyment fixed. Compare generalizing from the seven species with limiting the inference to them. Accept the inference from satiety to hunger. Its starting obligation still depends on which foods were included. -/
namespace Talmud.TheSevenSpeciesAndTheTimingOfBlessings
open Catalog

def paragraph15 : List String := ["מ\"מ", "קשיא", "מה", "להצד", "השוה", "שבהן", "שכן", "יש", "בהן", "צד", "מזבח", "אלא", "דיליף", "לה", "משבעת", "המינין", "מה", "שבעת", "המינין", "דבר", "שנהנה", "וטעון", "ברכה", "אף", "כל", "דבר", "שנהנה", "טעון", "ברכה"]
def paragraph16 : List String := ["מה", "לשבעת", "המינין", "שכן", "חייבין", "בבכורים", "ועוד", "התינח", "לאחריו", "לפניו", "מנין"]
def paragraph17 : List String := ["הא", "לא", "קשיא", "דאתי", "בקל", "וחומר", "כשהוא", "שבע", "מברך", "כשהוא", "רעב", "לכ\"ש"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev afterMeal (enjoy species restrictScope : Bool) := enjoy && (!restrictScope || species)
abbrev beforeMeal (after acceptsInference : Bool) := after && acceptsInference

theorem textualCase (s : Bool) :
    ((words.drop 23).take 6 = ["אף", "כל", "דבר", "שנהנה", "טעון", "ברכה"] ∧
     (words.drop 29).take 6 = ["מה", "לשבעת", "המינין", "שכן", "חייבין", "בבכורים"]) ∧
    ((afterMeal true s true ≠ afterMeal true s false) ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    ((words.drop 36).take 4 = ["התינח", "לאחריו", "לפניו", "מנין"] ∧
     (words.drop 46).take 6 = ["כשהוא", "שבע", "מברך", "כשהוא", "רעב", "לכ\"ש"]) ∧
    (beforeMeal (afterMeal true false r) true = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheSevenSpeciesAndTheTimingOfBlessings
