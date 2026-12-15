import VerifiedTalmud.Catalog
/-! 8a:12–14. First flag: sprinkling is compared to immersion; second: the priest is the one who burns the red heifer. Rabbi Meir makes the comparison, so sprinkling is required wherever immersion is; Rabbi Yose does not. He does not compare sprinkling to immersion; the sprinkling of the priest who burns the heifer is a mere added stringency, so the Yom Kippur High Priest is not sprinkled. -/
namespace Talmud.SprinklingLikeImmersionAndTheHeiferPriest
open Catalog

def paragraph12 : List String := ["והכא", "בהא", "קמיפלגי", "רבי", "מאיר", "סבר", "מקשינן", "הזאה", "לטבילה", "ור'", "יוסי", "סבר", "לא", "מקשינן", "הזאה", "לטבילה"]
def paragraph13 : List String := ["ורבי", "חנינא", "סגן", "הכהנים", "אי", "מקיש", "הזאה", "לטבילה", "אפילו", "כהן", "ביוה\"כ", "נמי", "אי", "לא", "מקיש", "הזאה", "לטבילה", "אפי'", "כהן", "השורף", "את", "הפרה", "נמי", "לא"]
def paragraph14 : List String := ["לעולם", "לא", "מקיש", "וכהן", "השורף", "את", "הפרה", "מעלה", "בעלמא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev needsSprinkling (compares heiferPriest : Bool) : Bool := compares || heiferPriest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 9).take 2 = ["ור'", "יוסי"]) else
  if p = «rabbi-hanina-segan-hakohanim» then decide ((words.drop 16).take 4 = ["ורבי", "חנינא", "סגן", "הכהנים"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 3).take 6 = ["רבי", "מאיר", "סבר", "מקשינן", "הזאה", "לטבילה"]) ∧
    (needsSprinkling true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 40).take 9 = ["לעולם", "לא", "מקיש", "וכהן", "השורף", "את", "הפרה", "מעלה", "בעלמא"]) ∧
    (needsSprinkling false h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.SprinklingLikeImmersionAndTheHeiferPriest
