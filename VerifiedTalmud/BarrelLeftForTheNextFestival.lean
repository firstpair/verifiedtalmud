import VerifiedTalmud.Catalog
/-! 26a:12–15. The first flag marks wine everyone has handled, the second the Festival itself. During the Festival that handling is treated as pure; afterwards it counts as impure. The first flag marks permission to finish selling after the Festival, which is Rabbi Yehuda’s view. For him the barrel need not be left; for the Rabbis, who forbid finishing it, it is left for the next Festival. -/
namespace Talmud.BarrelLeftForTheNextFestival
open Catalog

def paragraph12 : List String := ["גמ׳", "יתיב", "ר'", "אמי", "ורבי", "יצחק", "נפחא", "אקילעא", "דר'", "יצחק", "נפחא", "פתח", "חד", "ואמר", "מהו", "שיניחנה", "לרגל", "אחר"]
def paragraph13 : List String := ["א\"ל", "אידך", "יד", "הכל", "ממשמשין", "בה", "ואת", "אמרת", "יניחנה", "לרגל", "אחר", "א\"ל", "אטו", "עד", "האידנא", "לאו", "יד", "הכל", "ממשמשין", "בה", "א\"ל", "הכי", "השתא", "בשלמא", "עד", "האידנא", "טומאת", "עם", "הארץ", "ברגל", "רחמנא", "טהרה", "אלא", "השתא", "טמאה", "היא"]
def paragraph14 : List String := ["נימא", "כתנאי", "דתני", "חדא", "יניחנה", "לרגל", "אחר", "ותניא", "אידך", "לא", "יניחנה", "לרגל", "אחר", "מאי", "לאו", "תנאי", "היא"]
def paragraph15 : List String := ["לא", "הא", "דקתני", "יניחנה", "ר'", "יהודה", "והא", "דקתני", "לא", "יניחנה", "רבנן", "ותסברא", "הא", "רבי", "יהודה", "יגמור", "קאמר", "אלא", "הא", "דקתני", "לא", "יניחנה", "רבי", "יהודה", "והא", "דקתני", "יניחנה", "רבנן", "ומאי", "לא", "יניחנה", "שאין", "צריך", "להניחה:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev treatedAsPure (touchedByAll duringFestival : Bool) := !touchedByAll || duringFestival
abbrev leftForNext (mayFinish begun : Bool) := begun && !mayFinish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 3).take 4 = ["אמי", "ורבי", "יצחק", "נפחא"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 4).take 4 = ["ורבי", "יצחק", "נפחא", "אקילעא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 84).take 4 = ["רבי", "יהודה", "יגמור", "קאמר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 44).take 10 = ["טומאת", "עם", "הארץ", "ברגל", "רחמנא", "טהרה", "אלא", "השתא", "טמאה", "היא"]) ∧
    (treatedAsPure true true = true ∧ treatedAsPure true false = false ∧ treatedAsPure false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 89).take 10 = ["הא", "דקתני", "לא", "יניחנה", "רבי", "יהודה", "והא", "דקתני", "יניחנה", "רבנן"]) ∧
    (leftForNext true b = false ∧ leftForNext false true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BarrelLeftForTheNextFestival
