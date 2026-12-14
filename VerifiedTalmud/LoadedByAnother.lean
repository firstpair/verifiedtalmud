import VerifiedTalmud.Catalog
/-! 3a:6. The flags say the object was moved by moving his whole body, and that he carried it out. Rav asks whether moving one’s body counts as uprooting the object when another loaded it on him. He is liable, and this is unlike an object placed in his hand: there he did not move his body. -/
namespace Talmud.LoadedByAnother
open Catalog

def words : List String := ["בעי", "מיניה", "רב", "מרבי", "הטעינו", "חבירו", "אוכלין", "ומשקין", "והוציאן", "לחוץ", "מהו", "עקירת", "גופו", "כעקירת", "חפץ", "ממקומו", "דמי", "ומיחייב", "או", "דילמא", "לא", "א\"ל", "חייב", "ואינו", "דומה", "לידו", "מאי", "טעמא", "גופו", "נייח", "ידו", "לא", "נייח"]

abbrev liable (wholeBody carriedOut : Bool) : Bool := wholeBody && carriedOut

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["בעי", "מיניה", "רב"]) else
  if p = «rabi» then decide ((words.drop 2).take 3 = ["רב", "מרבי", "הטעינו"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 11).take 6 = ["עקירת", "גופו", "כעקירת", "חפץ", "ממקומו", "דמי"]) ∧
    (liable true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 22).take 4 = ["חייב", "ואינו", "דומה", "לידו"]) ∧
    (liable false true = false ∧ liable true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LoadedByAnother
