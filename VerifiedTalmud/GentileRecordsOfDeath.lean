import VerifiedTalmud.Catalog
/-! 29a:4–7. The flag says whether a Jewish court. Bolster lies. -/
namespace Talmud.GentileRecordsOfDeath
open Catalog

def paragraph4 : List String := ["ת\"ש", "שמע", "מב\"ד", "של", "ישראל", "שהיו", "אומרים", "איש", "פלוני", "מת", "איש", "פלוני", "נהרג", "ישיאו", "את", "אשתו", "מקומנטריסים", "של", "עובדי", "כוכבים", "איש", "פלוני", "מת", "איש", "פלוני", "נהרג", "אל", "ישיאו", "את", "אשתו"]
def paragraph5 : List String := ["מאי", "מת", "ומאי", "נהרג", "אילימא", "מת", "ממש", "ונהרג", "ממש", "דכוותיה", "גבי", "עובדי", "כוכבים", "אמאי", "אל", "ישיאו", "את", "אשתו", "הא", "קיי\"ל", "כל", "מסיח", "לפי", "תומו", "הימוני", "מהימני", "ליה"]
def paragraph6 : List String := ["אלא", "לאו", "מת", "יוצא", "למות", "ונהרג", "יוצא", "ליהרג", "וקתני", "בב\"ד", "של", "ישראל", "ישיאו", "את", "אשתו"]
def paragraph7 : List String := ["לעולם", "מת", "ממש", "ונהרג", "ממש", "דכוותיה", "גבי", "עובדי", "כוכבים", "אמאי", "לא", "והא", "קיי\"ל", "דכל", "מסיח", "לפי", "תומו", "הימוני", "מהימני", "הני", "מילי", "במילתא", "דלא", "שייכי", "בה", "אבל", "במילתא", "דשייכי", "בה", "עבדי", "לאחזוקי", "שקרייהו:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev marry5280 (israelCourt : Bool) : Bool := israelCourt

theorem textualCase  :
    ((words.drop 1).take 9 = ["שמע", "מב\"ד", "של", "ישראל", "שהיו", "אומרים", "איש", "פלוני", "מת"]) ∧
    (marry5280 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 101).take 3 = ["עבדי", "לאחזוקי", "שקרייהו:"]) ∧
    (marry5280 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileRecordsOfDeath
