import VerifiedTalmud.Catalog
/-! 15b:2–3. Count the sukka wall, the side post of an alleyway, the boards around a well and the cover of a grave as one each. The flags mark something animate and something edible. Like a scroll, the material must be neither. -/
namespace Talmud.AnimateWallsAndBillsOfDivorce
open Catalog

def paragraph2 : List String := ["גמ׳", "תניא", "ר'", "מאיר", "אומר", "כל", "דבר", "שיש", "בו", "רוח", "חיים", "אין", "עושין", "אותו", "לא", "דופן", "לסוכה", "ולא", "לחי", "למבוי", "לא", "פסין", "לביראות", "ולא", "גולל", "לקבר", "משום", "רבי", "יוסי", "הגלילי", "אמרו", "אף", "אין", "כותבין", "עליו", "גיטי", "נשים"]
def paragraph3 : List String := ["מאי", "טעמא", "דרבי", "יוסי", "הגלילי", "דתניא", "(דברים", "כד,", "א)", "ספר", "אין", "לי", "אלא", "ספר", "מניין", "לרבות", "כל", "דבר", "ת\"ל", "(דברים", "כד,", "א)", "וכתב", "לה", "מכל", "מקום", "אם", "כן", "מה", "ת\"ל", "ספר", "לומר", "לך", "מה", "ספר", "דבר", "שאין", "בו", "רוח", "חיים", "ואינו", "אוכל", "אף", "כל", "דבר", "שאין", "בו", "רוח", "חיים", "ואינו", "אוכל"]

def words : List String := paragraph2 ++ paragraph3
abbrev writable (animate food : Bool) := !animate && !food

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 4 = ["ר'", "מאיר", "אומר", "כל"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 26).take 4 = ["משום", "רבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 14).take 12 = ["לא", "דופן", "לסוכה", "ולא", "לחי", "למבוי", "לא", "פסין", "לביראות", "ולא", "גולל", "לקבר"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 72).take 7 = ["דבר", "שאין", "בו", "רוח", "חיים", "ואינו", "אוכל"]) ∧
    (writable false false = true ∧ writable a true = false ∧ writable true f = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> decide

end Talmud.AnimateWallsAndBillsOfDivorce
