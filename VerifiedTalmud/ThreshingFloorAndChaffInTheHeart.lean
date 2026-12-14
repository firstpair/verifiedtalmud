import VerifiedTalmud.Catalog
/-! 24b:18–19. Fifty cubits from the town, and likewise from a neighbour’s gourds, cucumbers, saplings and ploughed field. The inputs are the distance in cubits and whether the floor is permanent. The chaff flies, enters their heart and dries them out. The flags say the chaff reaches the crop and that the crop has such a heart. The reason for the ploughed field, given after this paragraph by Rabbi Abba bar Zavda or Rabbi Abba bar Zutra, is not modelled, and neither is named. -/
namespace Talmud.ThreshingFloorAndChaffInTheHeart
open Catalog

def paragraph18 : List String := ["מיתיבי", "מרחיקין", "גורן", "קבוע", "מן", "העיר", "חמשים", "אמה", "וכשם", "שמרחיקין", "מן", "העיר", "חמשים", "אמה", "כך", "מרחיקין", "מדלועיו", "ומקשואיו", "ומנטיעותיו", "ומנירו", "של", "חבירו", "חמשים", "אמה", "כדי", "שלא", "יזיק", "בשלמא", "לרב", "אשי", "ניחא", "אלא", "לאביי", "קשיא", "קשיא"]
def paragraph19 : List String := ["בשלמא", "ממקשואיו", "ומדלועיו", "דאזיל", "אבקא", "ואתי", "בליביה", "ומצוי", "ליה", "אלא", "מנירו", "אמאי", "א\"ר", "אבא", "בר", "זבדא", "ואיתימא", "ר'", "אבא", "בר", "זוטרא", "מפני"]

def words : List String := paragraph18 ++ paragraph19
abbrev farEnough (dist : Nat) (permanent : Bool) : Bool := !permanent || dist ≥ 50
abbrev chaffHarms (chaffReaches cropHasHeart : Bool) : Bool := chaffReaches && cropHasHeart

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 27).take 3 = ["בשלמא", "לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 1).take 7 = ["מרחיקין", "גורן", "קבוע", "מן", "העיר", "חמשים", "אמה"]) ∧
    (farEnough 50 true = true ∧ farEnough 49 true = false ∧ farEnough 10 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 38).take 6 = ["דאזיל", "אבקא", "ואתי", "בליביה", "ומצוי", "ליה"]) ∧
    (chaffHarms true true = true ∧ chaffHarms false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreshingFloorAndChaffInTheHeart
