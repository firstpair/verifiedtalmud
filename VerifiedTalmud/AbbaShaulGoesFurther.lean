import VerifiedTalmud.Catalog
/-! 74a:8–9. Where most of the men around her are fit, both statements give the same result. The flag is true when most of the men around her are fit. Rava rules in accordance with Abba Shaul. -/
namespace Talmud.AbbaShaulGoesFurther
open Catalog

def paragraph8 : List String := ["אלא", "למ\"ד", "לדברי", "המכשיר", "בה", "מכשיר", "בבתה", "אבא", "שאול", "מאי", "אתא", "לאשמועינן"]
def paragraph9 : List String := ["דאבא", "שאול", "עדיפא", "מדרבן", "גמליאל", "דאי", "מהתם", "ה\"א", "התם", "דרוב", "כשרין", "אצלה", "אבל", "היכא", "דרוב", "פסולין", "אצלה", "אימא", "לא", "צריכא", "אמר", "רבא", "הלכה", "כאבא", "שאול"]

def words : List String := paragraph8 ++ paragraph9
abbrev gamlielCase (majorityFit : Bool) := majorityFit
abbrev shaulCase (_majorityFit : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 7).take 2 = ["אבא", "שאול"]) else
  if p = «rabban-gamliel» then decide ((words.drop 16).take 1 = ["גמליאל"]) else
  if p = «rava» then decide ((words.drop 33).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «abba-shaul» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 5 = ["אבא", "שאול", "מאי", "אתא", "לאשמועינן"]) ∧
    (gamlielCase true = shaulCase true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 11 = ["התם", "דרוב", "כשרין", "אצלה", "אבל", "היכא", "דרוב", "פסולין", "אצלה", "אימא", "לא"]) ∧
    (gamlielCase m ≠ shaulCase m ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AbbaShaulGoesFurther
