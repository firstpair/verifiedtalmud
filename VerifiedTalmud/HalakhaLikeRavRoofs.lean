import VerifiedTalmud.Catalog
/-! 90b:2. Shmuel is asked to choose between his own view and Rav’s. The answer names Rav. Only Shmuel’s reply is recorded. -/
namespace Talmud.HalakhaLikeRavRoofs
open Catalog

def words : List String := ["אמר", "ליה", "רב", "חייא", "בר", "יוסף", "לשמואל", "הילכתא", "כוותך", "או", "הילכתא", "כרב", "אמר", "ליה", "הילכתא", "כרב"]

abbrev ruling (p : Person) : Option Person := if p = «shmuel-(amora)» then some «rav» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 3).take 3 = ["חייא", "בר", "יוסף"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["לשמואל"]) else
  if p = «rav» then decide ((words.drop 11).take 1 = ["כרב"]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 5 = ["הילכתא", "כוותך", "או", "הילכתא", "כרב"]) ∧
    (ruling «shmuel-(amora)» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 4 = ["אמר", "ליה", "הילכתא", "כרב"]) ∧
    (ruling «rav» = none ∧ ruling «shmuel-(amora)» ≠ ruling «rav») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalakhaLikeRavRoofs
