import VerifiedTalmud.Catalog
/-! 111a:24. Rabba receives the letter referring to Jacob. Ilfa supplies the additional narrative. Preserve the three roles separately. Follow the aligned explanation identifying the final endurance with remaining in the Land. The departure is intended only. -/
namespace Talmud.IlfasAdditionToTheLetterToRabba
open Catalog

def words : List String := ["שלחו", "ליה", "אחוהי", "לרבה", "יודע", "היה", "יעקב", "שצדיק", "גמור", "היה", "וכו'", "אילפא", "מוסיף", "בה", "דברים", "מעשה", "באחד", "שהיה", "מצטער", "על", "אשה", "אחת", "וביקש", "לירד", "כיון", "ששמע", "כזאת", "גלגל", "בעצמו", "עד", "יום", "מותו"]

inductive Stage where | intent | hearing | staying deriving DecidableEq
abbrev narrative := [Stage.intent,.hearing,.staying]

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 1 = ["לרבה"]) else
  if p = «jacob» then decide ((words.drop 6).take 1 = ["יעקב"]) else
  if p = «ilfa» then decide ((words.drop 11).take 1 = ["אילפא"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «jacob» = true ∧
     inPassage «ilfa» = true ∧
     (words.drop 0).take 4 = ["שלחו", "ליה", "אחוהי", "לרבה"] ∧
     (words.drop 6).take 4 = ["יעקב", "שצדיק", "גמור", "היה"] ∧
     (words.drop 11).take 4 = ["אילפא", "מוסיף", "בה", "דברים"]) ∧
    («rabbah-b-nachmani» ≠ «ilfa» ∧ «rabbah-b-nachmani» ≠ «jacob» ∧ «jacob» ≠ «ilfa») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «jacob» = true ∧
     inPassage «ilfa» = true ∧
     (words.drop 22).take 10 = ["וביקש", "לירד", "כיון", "ששמע", "כזאת", "גלגל", "בעצמו", "עד", "יום", "מותו"]) ∧
    (narrative.take 2 = [.intent,.hearing] ∧ narrative.drop 2 = [.staying]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IlfasAdditionToTheLetterToRabba
