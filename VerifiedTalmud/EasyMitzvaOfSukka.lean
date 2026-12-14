import VerifiedTalmud.Catalog
/-! 3a:12–13. It involves no monetary loss. The heat also befalls Israel at times, when the summer season extends to the festival. -/
namespace Talmud.EasyMitzvaOfSukka
open Catalog

def paragraph12 : List String := ["אלא", "שאין", "הקב\"ה", "בא", "בטרוניא", "עם", "בריותיו", "ואמאי", "קרי", "ליה", "מצוה", "קלה", "משום", "דלית", "ביה", "חסרון", "כיס"]
def paragraph13 : List String := ["מיד", "כל", "אחד", "[ואחד]", "נוטל", "והולך", "ועושה", "סוכה", "בראש", "גגו", "והקדוש", "ברוך", "הוא", "מקדיר", "עליהם", "חמה", "בתקופת", "תמוז", "וכל", "אחד", "ואחד", "מבעט", "בסוכתו", "ויוצא", "שנאמר", "(תהלים", "ב,", "ג)", "ננתקה", "את", "מוסרותימו", "ונשליכה", "ממנו", "עבותימו", "מקדיר", "והא", "אמרת", "אין", "הקדוש", "ברוך", "הוא", "בא", "בטרוניא", "עם", "בריותיו", "משום", "דישראל", "נמי", "זימני"]

def words : List String := paragraph12 ++ paragraph13
abbrev easyMitzva (monetaryLoss : Nat) : Bool := monetaryLoss == 0
abbrev fairTest (heat alsoBefallsIsrael : Bool) : Bool := !heat || alsoBefallsIsrael

theorem textualCase  :
    ((words.drop 10).take 7 = ["מצוה", "קלה", "משום", "דלית", "ביה", "חסרון", "כיס"]) ∧
    (easyMitzva 0 = true ∧ easyMitzva 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 62).take 4 = ["משום", "דישראל", "נמי", "זימני"]) ∧
    (fairTest true true = true ∧ fairTest true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EasyMitzvaOfSukka
