import VerifiedTalmud.Catalog
/-! 16b:19. Rav Yosef bar Minyumi reports it in the name of Rav Naḥman; the ruling continues in the next paragraph. The court said “go, give him”: the flags mark that order and that the debt is still unpaid; the order stands while the debt is owed. -/
namespace Talmud.GoGiveHimDenier
open Catalog

def words : List String := ["וכפרן", "הואיל", "ואתא", "לידן", "נימא", "ביה", "מלתא", "דאמר", "רב", "יוסף", "בר", "מניומי", "אמר", "רב", "נחמן", "אמרו", "לו", "צא", "תן", "לו"]

abbrev ordered (courtSaidGive : Bool) (stillOwes : Bool) : Bool := courtSaidGive && stillOwes
abbrev transmitter : Person := «rav-yosef-bar-minyumi»
abbrev source : Person := «rav-nachman-b-yaakov»

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-bar-minyumi» then decide ((words.drop 8).take 4 = ["רב", "יוסף", "בר", "מניומי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 13).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 8 = ["דאמר", "רב", "יוסף", "בר", "מניומי", "אמר", "רב", "נחמן"]) ∧
    (transmitter = «rav-yosef-bar-minyumi» ∧ source = «rav-nachman-b-yaakov») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 15).take 5 = ["אמרו", "לו", "צא", "תן", "לו"]) ∧
    (ordered true o = o ∧ ordered false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.GoGiveHimDenier
