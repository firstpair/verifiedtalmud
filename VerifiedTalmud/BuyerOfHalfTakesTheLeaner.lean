import VerifiedTalmud.Catalog
/-! 107b:7–8. The flag marks a sale of the southern half by name. Otherwise the buyer takes the leanest part. The first flag marks the southern half named, the second Rabbi Yoḥanan’s reading. Even when the south is named, the mishna assesses between them; so the assessment fixes the price, not which land he takes. -/
namespace Talmud.BuyerOfHalfTakesTheLeaner
open Catalog

def paragraph7 : List String := ["גמ׳", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "לוקח", "נוטל", "כחוש", "שבו", "א\"ל", "רבי", "חייא", "בר", "אבא", "לרבי", "יוחנן", "והא", "אנן", "משמנין", "ביניהן", "תנן", "א\"ל", "אדאכלת", "כפנייתא", "בבבל", "תרגימנא", "מסיפא"]
def paragraph8 : List String := ["דקתני", "סיפא", "חציה", "בדרום", "אני", "מוכר", "לך", "משמנין", "ביניהן", "ונוטל", "חציה", "בדרום", "ואמאי", "משמנין", "ביניהן", "והא", "חציה", "בדרום", "אמר", "ליה", "אלא", "לדמי", "ה\"נ", "לדמי:"]

def words : List String := paragraph7 ++ paragraph8
abbrev buyerPart (southNamed : Bool) : String := if southNamed then "south" else "leanest"
abbrev assessmentChoosesLand (southNamed yohananView : Bool) : Bool := !southNamed && !yohananView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 13).take 4 = ["חייא", "בר", "אבא", "לרבי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 4 = ["לוקח", "נוטל", "כחוש", "שבו"]) ∧
    (buyerPart false = "leanest") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y s : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 41).take 6 = ["ואמאי", "משמנין", "ביניהן", "והא", "חציה", "בדרום"]) ∧
    (assessmentChoosesLand true y = false ∧ assessmentChoosesLand s true = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases s <;> decide

end Talmud.BuyerOfHalfTakesTheLeaner
