import VerifiedTalmud.Catalog
/-! 20a:7–8. Compare the two possible starts of Nisan with the fixed short-month prediction in the objection. Apply the same day counts to Elul independently of the question about Adar. -/
namespace Talmud.VariableAdarAndExtendedElul
open Catalog

def paragraph7 : List String := ["אי", "אמרת", "בשלמא", "זמנין", "מלא", "וזמנין", "חסר", "משום", "הכי", "מחללינן", "אלא", "אי", "אמרת", "לעולם", "חסר", "אמאי", "מחללינן", "תיובתא"]
def paragraph8 : List String := ["כי", "אתא", "עולא", "אמר", "עברוה", "לאלול", "אמר", "עולא", "ידעי", "חברין", "בבלאי", "מאי", "טיבותא", "עבדינן", "בהדייהו"]

def words : List String := paragraph7 ++ paragraph8
abbrev nextMonth (start : Nat) (full : Bool) := start + if full then 30 else 29

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 20).take 1 = ["עולא"]) else
  false

theorem textualCase (a : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 3).take 4 = ["זמנין", "מלא", "וזמנין", "חסר"] ∧
     (words.drop 10).take 7 = ["אלא", "אי", "אמרת", "לעולם", "חסר", "אמאי", "מחללינן"]) ∧
    (nextMonth a false = a + 29 ∧ nextMonth a true ≠ a + 29) := by
  refine ⟨by decide, ?_⟩
  simp [nextMonth] <;> omega

theorem consequence (e : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 18).take 6 = ["כי", "אתא", "עולא", "אמר", "עברוה", "לאלול"]) ∧
    (nextMonth e true = nextMonth e false + 1) := by
  refine ⟨by decide, ?_⟩
  simp [nextMonth]

end Talmud.VariableAdarAndExtendedElul
