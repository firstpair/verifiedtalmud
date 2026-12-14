import VerifiedTalmud.Catalog
/-! 24a:3–4. A true flag marks a common risk. Death is common and a burst wineskin is not. Each flag records whether a ruling takes the risk into account. The paragraph only raises the difficulty. -/
namespace Talmud.MeirCommonRisk
open Catalog

def paragraph3 : List String := ["קשיא", "דרבי", "מאיר", "אדרבי", "מאיר", "אמר", "לך", "ר'", "מאיר", "מיתה", "שכיחא", "בקיעת", "הנוד", "לא", "שכיחא", "אפשר", "דמסר", "ליה", "לשומר"]
def paragraph4 : List String := ["קשיא", "דרבי", "יהודה", "אדרבי", "יהודה"]

def words : List String := paragraph3 ++ paragraph4
abbrev concern (common : Bool) := common
abbrev conflict (first second : Bool) := first != second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 1 = ["יהודה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 6 = ["מיתה", "שכיחא", "בקיעת", "הנוד", "לא", "שכיחא"]) ∧
    (concern a ≠ concern b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 5 = ["קשיא", "דרבי", "יהודה", "אדרבי", "יהודה"]) ∧
    (conflict a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MeirCommonRisk
