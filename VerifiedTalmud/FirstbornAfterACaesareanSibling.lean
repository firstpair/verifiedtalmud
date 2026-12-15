import VerifiedTalmud.Catalog
/-! 19b:1. The first flag marks a female born before it, the second an older sibling delivered through the wall of the womb. A male born after a female is already excluded by “that which opens the womb”. It excludes a male that emerged after a sibling born by caesarean section; a male with neither is a firstborn. -/
namespace Talmud.FirstbornAfterACaesareanSibling
open Catalog

def words : List String := ["אי", "למעוטי", "היכא", "דיצתה", "נקבה", "לפניו", "מפטר", "רחם", "נפקא", "אלא", "שמע", "מינה", "בכור", "למעוטי", "היכא", "דיוצא", "אחר", "יוצא", "דופן"]

abbrev firstborn (femaleBefore afterCaesarean : Bool) : Bool := !femaleBefore && !afterCaesarean

theorem textualCase (c : Bool) :
    ((words.drop 0).take 9 = ["אי", "למעוטי", "היכא", "דיצתה", "נקבה", "לפניו", "מפטר", "רחם", "נפקא"]) ∧
    (firstborn true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (x : Bool) :
    ((words.drop 12).take 7 = ["בכור", "למעוטי", "היכא", "דיוצא", "אחר", "יוצא", "דופן"]) ∧
    (firstborn false true = false ∧ firstborn false false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.FirstbornAfterACaesareanSibling
