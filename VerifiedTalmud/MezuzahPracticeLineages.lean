import VerifiedTalmud.Catalog
/-! 34a:1–2. The record keeps the first authority named in each pair. Rabba is paired with Rav Yosef and Rav with Shmuel. The ruling is stated in accordance with the pair Rav Ashi followed, as a stringency. -/
namespace Talmud.MezuzahPracticeLineages
open Catalog

def paragraph1 : List String := ["אדעתא", "דגינה", "הוא", "דעבידא"]
def paragraph2 : List String := ["אביי", "ורבא", "עבדי", "כרבה", "ורב", "יוסף", "ורב", "אשי", "עביד", "כרב", "ושמואל", "לחומרא", "והילכתא", "כרב", "ושמואל", "לחומרא"]

def words : List String := paragraph1 ++ paragraph2
abbrev follows (p : Person) : Option Person := if p = «abaye» ∨ p = «rava» then some «rabbah-b-nachmani» else if p = «rav-ashi» then some «rav» else none

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 4).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 5).take 1 = ["ורבא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 7).take 1 = ["כרבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 9).take 1 = ["יוסף"]) else
  if p = «rav-ashi» then decide ((words.drop 11).take 1 = ["אשי"]) else
  if p = «rav» then decide ((words.drop 13).take 1 = ["כרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 6 = ["אביי", "ורבא", "עבדי", "כרבה", "ורב", "יוסף"]) ∧
    (follows «abaye» = some «rabbah-b-nachmani» ∧ follows «rava» = some «rabbah-b-nachmani») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 6 = ["ורב", "אשי", "עביד", "כרב", "ושמואל", "לחומרא"] ∧
     (words.drop 16).take 4 = ["והילכתא", "כרב", "ושמואל", "לחומרא"]) ∧
    (follows «rav-ashi» = some «rav» ∧ follows «rav-ashi» ≠ follows «abaye») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MezuzahPracticeLineages
