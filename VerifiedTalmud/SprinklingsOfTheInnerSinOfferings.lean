import VerifiedTalmud.Catalog
/-! 47a:13–14. Their blood is sprinkled between the staves, on the Curtain and on the golden altar, three sites; missing any one placement disqualifies. For the bulls and goats that are burned, the blood goes on the Curtain and on the golden altar, two sites; between the staves is not listed. -/
namespace Talmud.SprinklingsOfTheInnerSinOfferings
open Catalog

def paragraph13 : List String := ["פר", "ושעיר", "של", "יום", "הכיפורים", "שחיטתן", "בצפון", "וקיבול", "דמן", "בכלי", "שרת", "בצפון", "ודמן", "טעון", "הזיה", "על", "בין", "הבדים", "ועל", "הפרוכת", "ועל", "מזבח", "הזהב", "מתנה", "אחת", "מהן", "מעכבת", "שירי", "הדם", "היה", "שופך", "על", "יסוד", "מערבי", "של", "מזבח", "החיצון", "ואם", "לא", "נתן", "לא", "עכב:"]
def paragraph14 : List String := ["פרים", "הנשרפים", "ושעירים", "הנשרפים", "שחיטתן", "בצפון", "וקיבול", "דמן", "בכלי", "שרת", "בצפון", "ודמן", "טעון", "הזיה", "על", "הפרוכת", "ועל", "מזבח", "הזהב"]

def words : List String := paragraph13 ++ paragraph14
abbrev sites (yomKippur : Bool) : Nat := if yomKippur then 3 else 2
abbrev valid (placed required : Nat) : Bool := placed == required

theorem textualCase  :
    ((words.drop 23).take 4 = ["מתנה", "אחת", "מהן", "מעכבת"]) ∧
    (sites true = 3 ∧ valid 3 (sites true) = true ∧ valid 2 (sites true) = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 53).take 8 = ["ודמן", "טעון", "הזיה", "על", "הפרוכת", "ועל", "מזבח", "הזהב"]) ∧
    (sites false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SprinklingsOfTheInnerSinOfferings
