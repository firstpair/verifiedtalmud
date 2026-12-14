import VerifiedTalmud.Catalog
/-! 46b:5–6. The flag records the husband’s objection. The rule makes her vow depend on his consent. A true flag marks a vow whose release is needed for the Sabbath. -/
namespace Talmud.VowsForSabbathNeed
open Catalog

def paragraph5 : List String := ["התם", "כדרב", "פנחס", "משמיה", "דרבא", "דאמר", "רב", "פנחס", "משמיה", "דרבא", "כל", "הנודרת", "על", "דעת", "בעלה", "היא", "נודרת"]
def paragraph6 : List String := ["ת\"ש", "נשאלין", "לנדרים", "של", "צורך", "השבת", "בשבת", "ואמאי", "לימא", "מי", "יימר", "דמזדקק", "ליה", "חכם", "התם", "אי", "לא", "מיזדקק", "ליה", "חכם", "סגיא", "ליה", "בג'", "הדיוטות", "הכא", "מי", "יימר", "דמיזדקק", "ליה", "חכם"]

def words : List String := paragraph5 ++ paragraph6
abbrev vowStands (husbandObjects : Bool) := !husbandObjects
abbrev annulOnSabbath (needed : Bool) := needed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["דרבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 7 = ["כל", "הנודרת", "על", "דעת", "בעלה", "היא", "נודרת"]) ∧
    (vowStands h = false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 6 = ["נשאלין", "לנדרים", "של", "צורך", "השבת", "בשבת"]) ∧
    (annulOnSabbath n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.VowsForSabbathNeed
