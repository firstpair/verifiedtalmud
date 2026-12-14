import VerifiedTalmud.Catalog
/-! 70a:17–18. One might have penalized them so that the law of eruv not be forgotten. The clause teaches that no penalty applies. Only the two single-resident cases of this clause are modeled. Abaye and Rabba differ on why the clause is taught, which is not modeled. -/
namespace Talmud.CedingRightsInCourtyard
open Catalog

def paragraph17 : List String := ["או", "לאחד", "שלא", "עירב", "למה", "לי", "מהו", "דתימא", "הני", "מילי", "היכא", "דמקצתן", "עירבו", "ומקצתן", "לא", "עירבו", "אבל", "היכא", "דכולן", "לא", "עירבו", "ליקנסינהו", "כדי", "שלא", "תשתכח", "תורת", "עירוב", "קמ\"ל"]
def paragraph18 : List String := ["אבל", "אין", "אחד", "שעירב", "נותן", "רשותו", "לאחד", "שלא", "עירב", "לאביי", "תנא", "סיפא", "לגלויי", "רישא", "לרבה", "איידי", "דתנא", "רישא", "תנא", "נמי", "סיפא"]

def words : List String := paragraph17 ++ paragraph18
abbrev mayCede (someMadeEruv penalized : Bool) := someMadeEruv || !penalized
abbrev valid (giverMadeEruv receiverMadeEruv : Bool) := !giverMadeEruv && receiverMadeEruv

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 37).take 1 = ["לאביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 42).take 1 = ["לרבה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 17).take 5 = ["היכא", "דכולן", "לא", "עירבו", "ליקנסינהו"]) ∧
    (mayCede false p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (g r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 28).take 9 = ["אבל", "אין", "אחד", "שעירב", "נותן", "רשותו", "לאחד", "שלא", "עירב"]) ∧
    (valid g r = true ↔ g = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

end Talmud.CedingRightsInCourtyard
