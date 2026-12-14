import VerifiedTalmud.Catalog
/-! 91b:3–6. The numbers are the debt and the prices. The debtor owed a thousand and sold two mansions for five hundred each, so together they equal the debt. The first number is what the buyer pays the creditor, the second what the creditor receives. Rami bar Hama compared the case to the orphans who raise the price by a dinar; Rava answers that here no one loses: he gives a thousand and takes a thousand. -/
namespace Talmud.TwoMansionsForAThousand
open Catalog

def paragraph3 : List String := ["ההוא", "גברא", "דהוו", "מסקי", "ביה", "אלפא", "זוזי", "הוו", "ליה", "תרי", "אפדני", "זבינהו", "חדא", "בחמש", "מאה", "וחדא", "בחמש", "מאה", "אתא", "בעל", "חוב", "טרפא", "לחדא", "מינייהו", "הדר", "קטריף", "לאידך"]
def paragraph4 : List String := ["שקל", "אלפא", "זוזי", "וקא", "אזיל", "לגביה", "א\"ל", "אי", "שויא", "לך", "אלפא", "זוזי", "לחיי", "ואי", "לא", "שקיל", "אלפא", "זוזי", "ואיסתלק"]
def paragraph5 : List String := ["סבר", "רמי", "בר", "חמא", "למימר", "היינו", "מתני'", "אם", "אמרו", "יתומים", "הרי", "אנו", "מעלין", "על", "נכסי", "אבינו", "יפה", "דינר"]
def paragraph6 : List String := ["א\"ל", "רבא", "מי", "דמי", "התם", "אית", "להו", "פסידא", "ליתמי", "הכא", "מי", "אית", "ליה", "פסידא", "אלפא", "יהיב", "ואלפא", "שקיל"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev lossToCreditor (paid seized : Nat) : Nat := seized - paid

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 47).take 4 = ["רמי", "בר", "חמא", "למימר"]) else
  if p = «rava» then decide ((words.drop 65).take 3 = ["רבא", "מי", "דמי"]) else
  false

theorem textualCase (x : Nat) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 11 = ["הוו", "ליה", "תרי", "אפדני", "זבינהו", "חדא", "בחמש", "מאה", "וחדא", "בחמש", "מאה"]) ∧
    (500 + 500 = 1000 ∧ lossToCreditor 500 1000 = 500) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 78).take 4 = ["אלפא", "יהיב", "ואלפא", "שקיל"]) ∧
    (lossToCreditor 1000 1000 = 0 ∧ lossToCreditor n n = 0) := by
  refine ⟨by decide, ?_⟩
  simp [lossToCreditor]

end Talmud.TwoMansionsForAThousand
