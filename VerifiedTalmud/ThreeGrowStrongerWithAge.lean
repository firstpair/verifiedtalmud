import VerifiedTalmud.Catalog
/-! 77b:11–12. Three: the fish, the snake and the pig. Enough to anoint a small limb of a day-old infant; the second flag marks the newborn. -/
namespace Talmud.ThreeGrowStrongerWithAge
open Catalog

def paragraph11 : List String := ["לבושה", "לא", "בושה", "גלימא", "שנעשה", "בו", "כגלם", "גולתא", "גלי", "ואיתיב", "פוריא", "שפרין", "ורבין", "עליה", "בור", "זינקא", "בור", "זה", "נקי", "סודרא", "סוד", "ה'", "ליראיו", "אפדנא", "אפיתחא", "דין", "ת\"ר", "שלשה", "כל", "זמן", "שמזקינין", "מוסיפין", "גבורה", "ואלו", "הן", "דג", "ונחש", "וחזיר:"]
def paragraph12 : List String := ["שמן", "כדי", "לסוך", "אבר", "קטן:", "אמרי", "דבי", "ר'", "ינאי", "שמן", "כדי", "לסוך", "אבר", "קטן", "של", "קטן", "בן", "יומו", "מיתיבי", "שמן", "כדי", "לסוך", "אבר", "קטן", "וקטן", "בן", "יומו", "מאי", "לאו", "אבר", "קטן", "דגדול", "ואבר", "גדול", "של", "קטן", "בן", "יומו", "אמרי", "לך", "דבי", "ר'", "ינאי", "לא", "ה\"ק", "שמן", "כדי", "לסוך", "אבר", "קטן", "של", "קטן", "בן", "יומו"]

def words : List String := paragraph11 ++ paragraph12
abbrev strongerWithAge (kinds : Nat) := kinds
abbrev measureIsLimbOfNewborn (smallLimb newborn : Bool) := smallLimb && newborn

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 46).take 4 = ["ינאי", "שמן", "כדי", "לסוך"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 27).take 6 = ["שלשה", "כל", "זמן", "שמזקינין", "מוסיפין", "גבורה"]) ∧
    (strongerWithAge 3 = n → n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold strongerWithAge
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 50).take 6 = ["אבר", "קטן", "של", "קטן", "בן", "יומו"]) ∧
    (measureIsLimbOfNewborn s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThreeGrowStrongerWithAge
