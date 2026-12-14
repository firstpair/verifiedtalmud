import VerifiedTalmud.Catalog
/-! 72a:4. Model Abaye’s proposal as a main region with a projecting strip. Only points beyond the main region in that strip change classification. Compare two points outside the main boundary. The extended region distinguishes them exactly when only one lies in the strip. -/
namespace Talmud.AbayeRiverStrip
open Catalog

def words : List String := ["ההוא", "גברא", "דאמר", "להו", "אנא", "מן", "שוט", "מישוט", "עמד", "רבי", "יצחק", "נפחא", "על", "רגליו", "ואמר", "שוט", "מישוט", "בין", "הנהרות", "עומדת", "וכי", "בין", "הנהרות", "עומדת", "מאי", "הוי", "אמר", "אביי", "אמר", "ר'", "חמא", "בר", "עוקבא", "אמר", "רבי", "יוסי", "בר'", "חנינא", "בין", "הנהרות", "הרי", "היא", "כגולה", "ליוחסין", "והיכא", "קיימא", "אמר", "ר'", "יוחנן", "מאיהי", "דקירא", "ולעיל", "והא", "אמר", "רבי", "יוחנן", "עד", "מעברתא", "דגיזמא", "אמר", "אביי", "רצועה", "נפקא"]

abbrev included (main strip : Bool) := main || strip

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 11).take 1 = ["נפחא"]) else
  if p = «abaye» then decide ((words.drop 27).take 1 = ["אביי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 48).take 1 = ["יוחנן"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 2 = ["יצחק", "נפחא"] ∧
     (words.drop 38).take 6 = ["בין", "הנהרות", "הרי", "היא", "כגולה", "ליוחסין"] ∧
     (words.drop 59).take 4 = ["אמר", "אביי", "רצועה", "נפקא"]) ∧
    (included m s ≠ m ↔ m = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 46).take 6 = ["אמר", "ר'", "יוחנן", "מאיהי", "דקירא", "ולעיל"] ∧
     (words.drop 56).take 3 = ["עד", "מעברתא", "דגיזמא"]) ∧
    (included false a ≠ included false b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AbayeRiverStrip
