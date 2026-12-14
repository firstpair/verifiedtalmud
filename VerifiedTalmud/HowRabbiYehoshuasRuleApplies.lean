import VerifiedTalmud.Catalog
/-! 67a:8–9. Rabbi Yehoshua’s rule as Rav Adda bar Ahava reports it (left unnamed, the catalog splits him). The flags mark pinching one sign and work below the red line. Rabbi Yohanan in Rabbi Bannaah’s name says this is the Mishnah’s layout and no more: a sin offering above the line does not turn into a burnt offering. -/
namespace Talmud.HowRabbiYehoshuasRuleApplies
open Catalog

def paragraph8 : List String := ["מדלא", "קאמר", "ליה", "הכי", "שמע", "מינה", "נחית", "רבי", "אליעזר", "לטעמיה", "דרבי", "יהושע", "דאמר", "רב", "אדא", "בר", "אהבה", "אומר", "היה", "רבי", "יהושע", "עולת", "העוף", "שעשאה", "למטה", "כמעשה", "חטאת", "לשם", "חטאת", "כיון", "שמלק", "בה", "סימן", "אחד", "נמשכת", "ונעשית", "חטא'", "העוף"]
def paragraph9 : List String := ["אי", "הכי", "חטאת", "העוף", "נמי", "שעשאה", "למעלה", "כמעשה", "העולה", "מכי", "מליק", "בה", "סימן", "אחד", "תימשך", "ותהוי", "עולת", "העוף", "וכ\"ת", "ה\"נ", "והא\"ר", "יוחנן", "משום", "רבי", "בנאה", "כך", "היא", "הצעה", "של", "משנה", "מאי", "לאו", "כך", "היא", "הצעה", "ותו", "לא"]

def words : List String := paragraph8 ++ paragraph9
abbrev becomesSinOffering (pinchedOneSign belowLine : Bool) := pinchedOneSign && belowLine

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 1 = ["אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 11).take 1 = ["יהושע"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 59).take 1 = ["יוחנן"]) else
  if p = «rabbi-bannaah» then decide ((words.drop 62).take 1 = ["בנאה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-bannaah» = true ∧
     (words.drop 6).take 6 = ["נחית", "רבי", "אליעזר", "לטעמיה", "דרבי", "יהושע"]) ∧
    (becomesSinOffering true true = true ∧ becomesSinOffering false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-bannaah» = true ∧
     (words.drop 63).take 5 = ["כך", "היא", "הצעה", "של", "משנה"]) ∧
    (becomesSinOffering p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HowRabbiYehoshuasRuleApplies
