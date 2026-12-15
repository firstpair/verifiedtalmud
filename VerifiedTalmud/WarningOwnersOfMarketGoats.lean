import VerifiedTalmud.Catalog
/-! 23b:15. Rav Yosef, and some say Rabbah, announced it; the module records both attributions. The owner is warned two or three times; if he heeds, well; if not, he is told to sit by the slaughter post and take his money. The flag marks heeding. -/
namespace Talmud.WarningOwnersOfMarketGoats
open Catalog

def words : List String := ["מכריז", "רב", "יוסף", "ואיתימא", "רבה", "דסלקין", "לעילא", "ודנחתין", "לתחתאה", "הני", "עיזי", "דשוקא", "דמפסדי", "מתרינן", "במרייהו", "תרי", "ותלתא", "זמנין", "אי", "ציית", "ציית", "ואי", "לא", "אמרין", "ליה", "תיב", "אמסחתא", "וקבל", "זוזך:"]

abbrev announcers : List Person := [«rav-yosef-b-chiyya», «rabbah-b-nachmani»]
abbrev mustSell (warnings : Nat) (heeded : Bool) : Bool := decide (2 ≤ warnings) && !heeded

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 4).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 5 = ["מכריז", "רב", "יוסף", "ואיתימא", "רבה"]) ∧
    (announcers.length = 2 ∧ ∀ p ∈ announcers, p = «rav-yosef-b-chiyya» ∨ p = «rabbah-b-nachmani») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 13).take 16 = ["מתרינן", "במרייהו", "תרי", "ותלתא", "זמנין", "אי", "ציית", "ציית", "ואי", "לא", "אמרין", "ליה", "תיב", "אמסחתא", "וקבל", "זוזך:"]) ∧
    (mustSell 2 h = !h ∧ mustSell 1 h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WarningOwnersOfMarketGoats
