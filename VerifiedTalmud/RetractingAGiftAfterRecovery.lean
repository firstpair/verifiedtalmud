import VerifiedTalmud.Catalog
/-! 153a:1–2. The first flag says the giver recovered, the second that the gift was made with a formal act of acquisition. Without such an act he retracts whether he keeps the property himself or gives it to others. With the act of acquisition the gift stands even after he recovers; Rav Huna could do nothing for him. -/
namespace Talmud.RetractingAGiftAfterRecovery
open Catalog

def paragraph1 : List String := ["סבור", "מיניה", "הני", "מילי", "לאחר", "אבל", "לעצמו", "לא", "אמר", "להו", "רב", "חסדא", "כי", "אתא", "רב", "הונא", "מכופרי", "פירשה", "בין", "לעצמו", "בין", "לאחרים"]
def paragraph2 : List String := ["ההוא", "דקנו", "מיניה", "אתא", "לקמיה", "דרב", "הונא", "אמר", "מאי", "איעבד", "לך", "דלא", "אקנית", "כדמקנו", "אינשי"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayRetract (recovered kinyan : Bool) : Bool := recovered && !kinyan

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 8).take 4 = ["אמר", "להו", "רב", "חסדא"]) else
  if p = «rav-huna» then decide ((words.drop 12).take 4 = ["כי", "אתא", "רב", "הונא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 17).take 5 = ["פירשה", "בין", "לעצמו", "בין", "לאחרים"]) ∧
    (mayRetract true false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 30).take 7 = ["מאי", "איעבד", "לך", "דלא", "אקנית", "כדמקנו", "אינשי"]) ∧
    (mayRetract r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RetractingAGiftAfterRecovery
