import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 83a:1, 83a:2, 83a:7. Use the objection in Rav Asi’s exchange with Rabbi Yoḥanan. Hold the woman’s belief in the vow fixed. Compare an active vow with an already annulled vow for the acts described. Compare the proposed component test with Rav Yosef’s indivisibility answer, further qualified by Abaye for offerings. Assume that wine is a source of deprivation so that annulment of the unit is available. The renewed objection assumes the restriction on contact with the dead causes no distress. On the response using Rabbi Meir’s teaching about reciprocal mourning, deprivation is present there too. Compare the scope of annulment, without deriving a new schedule of offerings. -/
namespace Talmud.TheIndivisibleNaziriteRestriction
open Catalog

def paragraph1 : List String := ["הרי", "זו", "סופגת", "את", "הארבעים", "הפר", "לה", "בעלה", "והיא", "לא", "ידעה", "שהפר", "לה", "והיתה", "שותה", "יין", "ומיטמאה", "למתים", "אינה", "סופגת", "את", "הארבעים"]
def paragraph2 : List String := ["ואי", "אמרת", "מפר", "למתענה", "ואין", "מפר", "לשאין", "מתענה", "דלמא", "מן", "יין", "דאית", "לה", "צערא", "הפר", "לה", "מן", "חרצן", "ומן", "זג", "לא", "הפר", "לה", "דהא", "לא", "אית", "לה", "צערא", "ותספוג", "את", "הארבעים"]
def paragraph7 : List String := ["איתיביה", "האשה", "שנדרה", "בנזיר", "ונטמאת", "ואחר", "כך", "הפר", "לה", "בעלה", "מביאה", "חטאת", "העוף", "ואין", "מביאה", "עולת", "העוף", "ואי", "אמרת", "מפר", "למתענה", "ואין", "מפר", "לשאין", "מתענה"]
def context82bp4 : List String := ["איתיביה", "האשה", "שנדרה", "בנזיר", "והיתה", "שותה", "יין", "ומטמאה", "למתים"]
def context82bp3 : List String := ["ואיכא", "דאמרי", "בעא", "מיניה", "רב", "אסי", "מרבי", "יוחנן", "נדרה", "משתי", "ככרות", "באחת", "מתענה", "ובאחת", "אין", "מתענה", "מהו", "א\"ל", "מפר", "למתענה", "ואין", "מפר", "לשאין", "מתענה"]
def context83ap3 : List String := ["אמר", "רב", "יוסף", "אין", "נזירות", "לחצאין"]
def context83ap4 : List String := ["א\"ל", "אביי", "הא", "קרבן", "לחצי", "נזירות", "איכא", "אלא", "אמר", "אביי", "אין", "נזירות", "לחצאין", "ואין", "קרבן", "לחצאין"]
def context83bp1 : List String := ["דלמא", "מיין", "דאית", "לה", "צערא", "הפר", "לה", "מטומאת", "מת", "דלית", "לה", "צערא", "לא", "הפר", "לה"]
def context83bp2 : List String := ["אמרי", "טומאת", "מת", "נמי", "אית", "לה", "צערא", "דכתיב", "(קהלת", "ז,", "ב)", "והחי", "יתן", "אל", "לבו", "ותניא", "היה", "ר'", "מאיר", "אומר", "מאי", "דכתיב", "והחי", "יתן", "אל", "לבו", "דיספוד", "יספדון", "ליה", "דיבכון", "יבכון", "ליה", "דיקבר", "יקברוניה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph7

def penalized (vowActive conduct : Bool) := vowActive && conduct
def removed (asUnit afflicts : Bool) := asUnit || afflicts

def inPassage (p : Person) : Bool :=
  if p = «rav-asi-unspecified-bavli» then decide ((context82bp3.drop 4).take 2 = ["רב", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context82bp3.drop 6).take 2 = ["מרבי", "יוחנן"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context83ap3.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «abaye» then decide ((context83ap4.drop 8).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-meir» then decide ((context83bp2.drop 18).take 2 = ["מאיר", "אומר"]) else
  false

theorem notice (c : Bool) :
    (inPassage «rav-asi-unspecified-bavli» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context82bp4.drop 0).take 4 = ["איתיביה", "האשה", "שנדרה", "בנזיר"] ∧
     (words.drop 5).take 8 = ["הפר", "לה", "בעלה", "והיא", "לא", "ידעה", "שהפר", "לה"] ∧
     (words.drop 18).take 4 = ["אינה", "סופגת", "את", "הארבעים"]) ∧
    (penalized true c ≠ penalized false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem parts (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 31).take 14 = ["מן", "יין", "דאית", "לה", "צערא", "הפר", "לה", "מן", "חרצן", "ומן", "זג", "לא", "הפר", "לה"]) ∧
    (removed true a ≠ removed false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem mourning (a : Bool) :
    (inPassage «rav-asi-unspecified-bavli» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (context83bp1.drop 7).take 8 = ["מטומאת", "מת", "דלית", "לה", "צערא", "לא", "הפר", "לה"] ∧
     (context83bp2.drop 1).take 6 = ["טומאת", "מת", "נמי", "אית", "לה", "צערא"] ∧
     (words.drop 55).take 8 = ["שנדרה", "בנזיר", "ונטמאת", "ואחר", "כך", "הפר", "לה", "בעלה"] ∧
     (words.drop 72).take 6 = ["מפר", "למתענה", "ואין", "מפר", "לשאין", "מתענה"]) ∧
    (removed true a = removed false a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheIndivisibleNaziriteRestriction
