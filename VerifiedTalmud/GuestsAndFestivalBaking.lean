import VerifiedTalmud.Catalog
/-! 46b:5. Festival baking for a weekday when guests might arrive. Only these two positions are modelled. -/
namespace Talmud.GuestsAndFestivalBaking
open Catalog

def words : List String := ["רב", "חסדא", "אמר", "לוקה", "לא", "אמרינן", "הואיל", "ומיקלעי", "ליה", "אורחים", "חזי", "ליה", "רבה", "אמר", "אינו", "לוקה", "אמרינן", "הואיל"]

def excuse (p : Person) (guestsPossible : Bool) := decide (p = «rabbah-b-nachmani») && guestsPossible
def liable (p : Person) (guestsPossible : Bool) := !(excuse p guestsPossible)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 2 = ["רב", "חסדא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 12).take 2 = ["רבה", "אמר"]) else
  false

theorem difference (g : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 3).take 4 = ["לוקה", "לא", "אמרינן", "הואיל"] ∧
     (words.drop 14).take 4 = ["אינו", "לוקה", "אמרינן", "הואיל"]) ∧
    (liable «rav-chisda» g ≠ liable «rabbah-b-nachmani» g ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem possibleUse  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 7).take 5 = ["ומיקלעי", "ליה", "אורחים", "חזי", "ליה"]) ∧
    (liable «rav-chisda» true = true ∧ liable «rabbah-b-nachmani» true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuestsAndFestivalBaking
