import VerifiedTalmud.Catalog
/-! 96b:18–19. The first flag says the axe broke in ordinary use; the second that witnesses attest he did not deviate from its use. Rava exempts him once witnesses show ordinary use, as with an animal that died from its work. Rav told such a borrower to pay the value of a proper axe, so without witnesses he pays. -/
namespace Talmud.BrokenAxeAndWitnessesOfProperUse
open Catalog

def paragraph18 : List String := ["ההוא", "גברא", "דשאיל", "נרגא", "מחבריה", "איתבר", "אתא", "לקמיה", "דרבא", "אמר", "ליה", "זיל", "אייתי", "סהדי", "דלאו", "שנית", "ביה", "ואיפטר"]
def paragraph19 : List String := ["ואי", "ליכא", "סהדי", "מאי", "ת\"ש", "דההוא", "גברא", "דשאיל", "נרגא", "מחבריה", "ואיתבר", "אתא", "לקמיה", "דרב", "א\"ל", "זיל", "שלים", "ליה", "נרגא", "מעליא"]

def words : List String := paragraph18 ++ paragraph19
abbrev borrowerPays (brokeInUse witnessesNoDeviation : Bool) : Bool := !(brokeInUse && witnessesNoDeviation)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 7).take 2 = ["לקמיה", "דרבא"]) else
  if p = «rav» then decide ((words.drop 30).take 2 = ["לקמיה", "דרב"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 7 = ["זיל", "אייתי", "סהדי", "דלאו", "שנית", "ביה", "ואיפטר"]) ∧
    (borrowerPays b true = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 33).take 5 = ["זיל", "שלים", "ליה", "נרגא", "מעליא"]) ∧
    (borrowerPays b false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BrokenAxeAndWitnessesOfProperUse
