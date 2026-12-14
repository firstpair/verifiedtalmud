import VerifiedTalmud.Catalog
/-! 20b:8–9. A true flag marks a positive commandment bound to a time. The question is why sanctifying the day differs. The flags record that the statement says biblical law and that the answer says rabbinic law. -/
namespace Talmud.TimeBoundKiddush
open Catalog

def paragraph8 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "נשים", "חייבות", "בקדוש", "היום", "דבר", "תורה", "אמאי", "מצות", "עשה", "שהזמן", "גרמא", "הוא", "וכל", "מצות", "עשה", "שהזמן", "גרמא", "נשים", "פטורות", "אמר", "אביי", "מדרבנן"]
def paragraph9 : List String := ["א\"ל", "רבא", "והא", "דבר", "תורה", "קאמר", "ועוד", "כל", "מצות", "עשה", "נחייבינהו", "מדרבנן"]

def words : List String := paragraph8 ++ paragraph9
abbrev exempt (timeBound : Bool) := timeBound
abbrev fits (statedBiblical answerRabbinic : Bool) := !(statedBiblical && answerRabbinic)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 25).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 28).take 1 = ["רבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 7 = ["וכל", "מצות", "עשה", "שהזמן", "גרמא", "נשים", "פטורות"]) ∧
    (exempt t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 4 = ["והא", "דבר", "תורה", "קאמר"]) ∧
    (fits s r = false ↔ s = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.TimeBoundKiddush
