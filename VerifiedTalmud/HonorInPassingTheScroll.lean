import VerifiedTalmud.Catalog
/-! 40b:6–7. Consider two possible explanations of the ceremony. First exclude independent honor for the High Priest. Exhibit an account of the entire ceremony in honor of the High Priest without requiring permission to honor a student in a teacher’s presence. -/
namespace Talmud.HonorInPassingTheScroll
open Catalog

def paragraph6 : List String := ["גמ׳", "שמעת", "מינה", "חולקין", "כבוד", "לתלמיד", "במקום", "הרב"]
def paragraph7 : List String := ["אמר", "אביי", "כולה", "משום", "כבודו", "דכ\"ג", "הוא"]

def words : List String := paragraph6 ++ paragraph7
abbrev explained (student highPriest : Bool) := student || highPriest

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 9).take 1 = ["אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 7 = ["שמעת", "מינה", "חולקין", "כבוד", "לתלמיד", "במקום", "הרב"]) ∧
    (explained s false = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 7 = ["אמר", "אביי", "כולה", "משום", "כבודו", "דכ\"ג", "הוא"]) ∧
    (explained false true = true ∧ explained false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HonorInPassingTheScroll
