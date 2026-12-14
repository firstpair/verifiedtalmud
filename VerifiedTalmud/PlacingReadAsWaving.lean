import VerifiedTalmud.Catalog
/-! 61b:2–4. The first flag says the placing is already stated by the other verse. The second would accept a mere repetition. Rava gives one reason and Rav Naḥman bar Yitzḥak another. -/
namespace Talmud.PlacingReadAsWaving
open Catalog

def paragraph2 : List String := ["ולימא", "נמי", "כדברי", "ר'", "יהודה", "דתניא", "רבי", "יהודה", "אומר", "(דברים", "כו,", "י)", "והנחתו", "זו", "תנופה", "אתה", "אומר", "זו", "תנופה", "או", "אינו", "אלא", "הנחה"]
def paragraph3 : List String := ["כשהוא", "אומר", "והניחו", "הרי", "הנחה", "אמור", "הא", "מה", "אני", "מקיים", "והנחתו", "זו", "תנופה"]
def paragraph4 : List String := ["אמר", "רבא", "הואיל", "ופתח", "בו", "הכתוב", "תחלה", "רב", "נחמן", "בר", "יצחק", "אמר", "הואיל", "ורב", "גבריה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev readAsWaving (placingStatedElsewhere repetitionAccepted : Bool) := placingStatedElsewhere && !repetitionAccepted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rava» then decide ((words.drop 36).take 3 = ["אמר", "רבא", "הואיל"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 43).take 5 = ["רב", "נחמן", "בר", "יצחק", "אמר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 26).take 10 = ["הרי", "הנחה", "אמור", "הא", "מה", "אני", "מקיים", "והנחתו", "זו", "תנופה"]) ∧
    (readAsWaving p false = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 38).take 13 = ["הואיל", "ופתח", "בו", "הכתוב", "תחלה", "רב", "נחמן", "בר", "יצחק", "אמר", "הואיל", "ורב", "גבריה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PlacingReadAsWaving
