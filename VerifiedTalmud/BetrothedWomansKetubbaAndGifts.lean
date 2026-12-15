import VerifiedTalmud.Catalog
/-! 145a:4–5. The flags say she died and that the local custom is to return the gifts. The difference is the claim “give me my husband”: where he died, she returns nothing. A virgin collects two hundred dinars and a widow one hundred; where she died, the gifts are returned only where that is the custom. -/
namespace Talmud.BetrothedWomansKetubbaAndGifts
open Catalog

def paragraph4 : List String := ["רבי", "יהודה", "הנשיא", "היינו", "תנא", "קמא", "אלא", "לאו", "תנו", "לי", "בעלי", "ואשמח", "עמו", "איכא", "בינייהו"]
def paragraph5 : List String := ["וחסורי", "מחסרא", "והכי", "קתני", "המארס", "את", "האשה", "בתולה", "גובה", "מאתים", "ואלמנה", "מנה", "בד\"א", "דהדר", "ביה", "איהו", "אבל", "מתה", "מקום", "שנהגו", "להחזיר", "מחזירין", "מקום", "שנהגו", "שלא", "להחזיר", "אין", "מחזירין", "ודוקא", "שמתה", "היא", "אבל", "מת", "הוא", "אין", "מחזירין", "מאי", "טעמא", "יכולה", "היא", "שתאמר", "תנו", "לי", "בעלי", "ואשמח", "עמו"]

def words : List String := paragraph4 ++ paragraph5
abbrev ketubba (virgin : Bool) : Nat := if virgin then 200 else 100
abbrev mustReturn (sheDied customReturn : Bool) : Bool := sheDied && customReturn
abbrev differsOnClaim (p : Person) : Bool := decide (p = «rabi»)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 3 = ["רבי", "יהודה", "הנשיא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 6 = ["רבי", "יהודה", "הנשיא", "היינו", "תנא", "קמא"]) ∧
    (differsOnClaim «rabi» = true ∧ mustReturn false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 22).take 5 = ["בתולה", "גובה", "מאתים", "ואלמנה", "מנה"]) ∧
    (ketubba true = 200 ∧ ketubba false = 100 ∧ mustReturn true true = true ∧ mustReturn true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothedWomansKetubbaAndGifts
