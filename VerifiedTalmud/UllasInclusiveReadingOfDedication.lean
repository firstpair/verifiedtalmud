import VerifiedTalmud.Catalog
/-! 32a:10–11. Use false for maintenance property and true for altar property. Test effectiveness of a subsequent dedication to priests. Encode Ulla’s inclusive reading of all as extending the rule to altar property. -/
namespace Talmud.UllasInclusiveReadingOfDedication
open Catalog

def paragraph10 : List String := ["והא", "לא", "תני", "הכי", "דתניא", "בברייתא", "הקדש", "עילוי", "קדשי", "בדק", "הבית", "מחרימין", "אותם", "חרמי", "כהנים", "ועוד", "הא", "תניא", "קדשי", "מזבח", "שהקדישו", "לחרמי", "כהנים", "מה", "שעשה", "עשוי", "תיובתא", "דרב", "הונא", "תיובתא"]
def paragraph11 : List String := ["והא", "רב", "הונא", "קרא", "קאמר", "אמר", "עולא", "אמר", "קרא", "חרם", "כל", "חרם"]

def words : List String := paragraph10 ++ paragraph11
abbrev effective (altar inclusive : Bool) := !altar || inclusive

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 27).take 2 = ["דרב", "הונא"]) else
  if p = «ulla» then decide ((words.drop 36).take 1 = ["עולא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 8).take 7 = ["קדשי", "בדק", "הבית", "מחרימין", "אותם", "חרמי", "כהנים"] ∧
     (words.drop 18).take 12 = ["קדשי", "מזבח", "שהקדישו", "לחרמי", "כהנים", "מה", "שעשה", "עשוי", "תיובתא", "דרב", "הונא", "תיובתא"]) ∧
    (effective false false = true ∧ effective true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 35).take 7 = ["אמר", "עולא", "אמר", "קרא", "חרם", "כל", "חרם"]) ∧
    ((effective true i = true ∧ effective false i = true) ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.UllasInclusiveReadingOfDedication
