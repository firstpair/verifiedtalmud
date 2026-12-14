import VerifiedTalmud.Catalog
/-! 79b:7–9. Mar Zutra reports Ameimar’s ruling to Rav Ashi, who rules the other way. The closing words follow Rav. The earlier report of Shmuel’s anger at a ruling like Rav shows that the two disagreed. -/
namespace Talmud.AmemarAndRavAshiRule
open Catalog

def paragraph7 : List String := ["ונימא", "מדמתניתא", "לא", "פליגי", "אמוראי", "נמי", "לא", "פליגי", "ותסברא", "הא", "רב", "יוסף", "בריה", "דרב", "מנשיא", "מדוויל", "עבד", "עובדא", "כוותיה", "דרב", "ואיקפיד", "שמואל", "ואמר", "כ\"ע", "כיילי", "ליה", "בקבא", "זוטא", "והאי", "מדרבנן", "כיילי", "ליה", "בקבא", "רבה", "ואי", "סלקא", "דעתך", "לא", "פליגי", "אמאי", "קא", "מקפיד"]
def paragraph8 : List String := ["דילמא", "כי", "עבד", "עובדא", "במכחשתו"]
def paragraph9 : List String := ["אמר", "ליה", "מר", "זוטרא", "לרב", "אשי", "הכי", "אמר", "אמימר", "הילכתא", "כוותיה", "דשמואל", "ורב", "אשי", "אמר", "הילכתא", "כוותיה", "דרב", "והילכתא", "כוותיה", "דרב"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev rulesLike (p : Person) : Option Person := if p = «amemar» then some «shmuel-(amora)» else if p = «rav-ashi» then some «rav» else none
abbrev conclusion : Person := «rav»

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 57).take 2 = ["כוותיה", "דשמואל"]) else
  if p = «rav» then decide ((words.drop 62).take 3 = ["הילכתא", "כוותיה", "דרב"]) else
  if p = «mar-zutra» then decide ((words.drop 49).take 2 = ["מר", "זוטרא"]) else
  if p = «rav-ashi» then decide ((words.drop 51).take 2 = ["לרב", "אשי"]) else
  if p = «amemar» then decide ((words.drop 55).take 1 = ["אמימר"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 53).take 6 = ["הכי", "אמר", "אמימר", "הילכתא", "כוותיה", "דשמואל"]) ∧
    (rulesLike «amemar» = some «shmuel-(amora)» ∧ rulesLike «rav-ashi» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 16).take 6 = ["עבד", "עובדא", "כוותיה", "דרב", "ואיקפיד", "שמואל"]) ∧
    (rulesLike «rav-ashi» = some conclusion ∧ rulesLike «amemar» ≠ some conclusion) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AmemarAndRavAshiRule
