import VerifiedTalmud.Catalog
/-! 30a:15. Read the abbreviation as Yehoshua ben Levi. Preserve the order sharp, bitter, sweet in the initial gloss. Compare the named examples in the two explanations. The three taste categories are shared. -/
namespace Talmud.TwoGlossesOfThreeWineCategories
open Catalog

def words : List String := ["אריב\"ל", "שלש", "יינות", "הן", "ואין", "בהן", "משום", "גילוי", "ואלו", "הן", "חד", "מר", "מתוק", "חד", "טילא", "חריפא", "דמצרי", "זיקי", "מר", "ירנקא", "מתוק", "חוליא", "רב", "חמא", "מתני", "לעילויא", "חד", "חמר", "ופלפלין", "מר", "אפסינתין", "מתוק", "מי", "בארג"]

inductive Taste where | sharp | bitter | sweet deriving DecidableEq
inductive Example where | acrid | yarneka | sweetened | pepper | wormwood | barg deriving DecidableEq
def gloss (hama : Bool) : Taste → Example
  | .sharp => if hama then .pepper else .acrid
  | .bitter => if hama then .wormwood else .yarneka
  | .sweet => if hama then .barg else .sweetened

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 0).take 1 = ["אריב\"ל"]) else
  if p = «rav-hama» then decide ((words.drop 22).take 2 = ["רב", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-hama» = true ∧
     (words.drop 10).take 3 = ["חד", "מר", "מתוק"] ∧
     (words.drop 13).take 9 = ["חד", "טילא", "חריפא", "דמצרי", "זיקי", "מר", "ירנקא", "מתוק", "חוליא"]) ∧
    ([Taste.sharp,.bitter,.sweet].map (gloss false) = [.acrid,.yarneka,.sweetened]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Taste) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-hama» = true ∧
     (words.drop 22).take 12 = ["רב", "חמא", "מתני", "לעילויא", "חד", "חמר", "ופלפלין", "מר", "אפסינתין", "מתוק", "מי", "בארג"]) ∧
    (gloss true t ≠ gloss false t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoGlossesOfThreeWineCategories
