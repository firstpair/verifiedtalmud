import VerifiedTalmud.Catalog
/-! 85b:15–16. Jerusalem, Tyre and Gush Ḥalav, three places; then to the man in the field, four in all. The flags mark that he had the oil and that a golden cup full of oil was brought to him. He looked poor, but both were true. -/
namespace Talmud.TheOilMerchantOfGushHalav
open Catalog

def paragraph15 : List String := ["הלך", "לירושלים", "אמרו", "לו", "לך", "לצור", "הלך", "לצור", "אמרו", "לו", "לך", "לגוש", "חלב", "הלך", "לגוש", "חלב", "אמרו", "לו", "לך", "אצל", "פלוני", "לשדה", "הלז", "ומצאו", "שהיה", "עוזק", "תחת", "זיתיו", "אמר", "לו", "יש", "לך", "שמן", "במאה", "ריבוא", "שאני", "צריך", "אמר", "לו", "המתן", "לי", "עד", "שאסיים", "מלאכתי", "המתין", "עד", "שסיים", "מלאכתו"]
def paragraph16 : List String := ["לאחר", "שסיים", "מלאכתו", "הפשיל", "כליו", "לאחוריו", "והיה", "מסקל", "ובא", "בדרך", "אמר", "לו", "יש", "לך", "שמן", "במאה", "ריבוא", "כמדומה", "אני", "ששחוק", "שחקו", "בי", "היהודים", "כיון", "שהגיע", "לעירו", "הוציאה", "לו", "שפחתו", "קומקמום", "של", "חמין", "ורחץ", "בו", "ידיו", "ורגליו", "הוציאה", "לו", "ספל", "של", "זהב", "מליאה", "שמן", "וטבל", "בו", "ידיו", "ורגליו", "לקיים", "מה", "שנאמר", "וטובל", "בשמן", "רגלו"]

def words : List String := paragraph15 ++ paragraph16
abbrev places (visited : Nat) : Nat := visited + 1
abbrev wealthy (hasOil goldCup : Bool) : Bool := hasOil && goldCup

theorem textualCase  :
    ((words.drop 0).take 13 = ["הלך", "לירושלים", "אמרו", "לו", "לך", "לצור", "הלך", "לצור", "אמרו", "לו", "לך", "לגוש", "חלב"]) ∧
    (places 3 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    ((words.drop 84).take 7 = ["הוציאה", "לו", "ספל", "של", "זהב", "מליאה", "שמן"]) ∧
    (wealthy true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TheOilMerchantOfGushHalav
