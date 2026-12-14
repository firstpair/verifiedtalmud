import VerifiedTalmud.Catalog
/-! 59a:6. Code Rabbi Natan’s explanation as true and that of the Rabbis as false. Number Rav Ketina’s own explanation 0, Rabbi Natan’s 1, the Rabbis’ 2 and Rav Aḥa bar Yaakov’s 3. -/
namespace Talmud.EarthquakeExplanations
open Catalog

def words : List String := ["ורב", "קטינא", "דידיה", "אמר", "סופק", "כפיו", "שנאמר", "(יחזקאל", "כא,", "כב)", "וגם", "אני", "אכה", "כפי", "אל", "כפי", "והניחותי", "חמתי", "רבי", "נתן", "אומר", "אנחה", "מתאנח", "שנאמר", "(יחזקאל", "ה,", "יג)", "והניחותי", "חמתי", "בם", "והנחמתי", "ורבנן", "אמרי", "בועט", "ברקיע", "שנאמר", "(ירמיהו", "כה,", "ל)", "הידד", "כדורכים", "יענה", "אל", "כל", "יושבי", "הארץ", "רב", "אחא", "בר", "יעקב", "אמר", "דוחק", "את", "רגליו", "תחת", "כסא", "הכבוד", "שנאמר", "(ישעיהו", "סו,", "א)", "כה", "אמר", "ה'", "השמים", "כסאי", "והארץ", "הדום", "רגלי:"]

abbrev sameView (a b : Bool) := a == b

def inPassage (p : Person) : Bool :=
  if p = «rav-ketina» then decide ((words.drop 1).take 1 = ["קטינא"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 19).take 1 = ["נתן"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 47).take 3 = ["אחא", "בר", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rav-ketina» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 21).take 2 = ["אנחה", "מתאנח"] ∧
     (words.drop 33).take 2 = ["בועט", "ברקיע"]) ∧
    (sameView true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Nat) :
    (inPassage «rav-ketina» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 51).take 6 = ["דוחק", "את", "רגליו", "תחת", "כסא", "הכבוד"]) ∧
    (v < 4 → v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EarthquakeExplanations
