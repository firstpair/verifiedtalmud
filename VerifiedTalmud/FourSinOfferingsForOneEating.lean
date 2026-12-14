import VerifiedTalmud.Catalog
/-! 102a:11–12. Four sin offerings, for impurity, forbidden fat, notar and Yom Kippur, and one guilt offering for misuse. He adds carrying out in the mouth to the four. -/
namespace Talmud.FourSinOfferingsForOneEating
open Catalog

def paragraph11 : List String := ["אמר", "רב", "ביבי", "בר", "אביי", "אף", "אנן", "נמי", "תנינא", "יש", "אוכל", "אכילה", "אחת", "וחייב", "עליה", "ד'", "חטאות", "ואשם", "אחד", "הטמא", "שאכל", "חלב", "והוא", "נותר", "מן", "המוקדשין", "ביוה\"כ"]
def paragraph12 : List String := ["רבי", "מאיר", "אומר", "אף", "אם", "היתה", "שבת", "והוציאו", "[בפיו]", "חייב", "אמרו", "לו", "אינו", "מן", "השם", "ואמאי", "הא", "אין", "דרך", "הוצאה", "בכך", "אלא", "כיון", "דקא", "מיכוין", "מחשבתו", "משויא", "ליה", "מקום", "הכא", "נמי", "כיון", "דקא", "מיכוין", "מחשבתו", "משויא", "ליה", "מקום:"]

def words : List String := paragraph11 ++ paragraph12


def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((words.drop 1).take 4 = ["רב", "ביבי", "בר", "אביי"]) else
  if p = «rabbi-meir» then decide ((words.drop 27).take 3 = ["רבי", "מאיר", "אומר"]) else
  false

theorem textualCase (sin guilt : Nat) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 9 = ["ואשם", "אחד", "הטמא", "שאכל", "חלב", "והוא", "נותר", "מן", "המוקדשין"]) ∧
    (sin = 4 → guilt = 1 → sin + guilt = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (sin : Nat) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 30).take 5 = ["אף", "אם", "היתה", "שבת", "והוציאו"]) ∧
    (sin = 4 → sin + 1 = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourSinOfferingsForOneEating
