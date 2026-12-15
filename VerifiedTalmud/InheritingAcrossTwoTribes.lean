import VerifiedTalmud.Catalog
/-! 111a:1–2. Use distinct parental tribes and two available inheritances. Apply the priority proposed in this baraita to both estates. Compare eligibility alone with the proposed extension of paternal precedence to a competing son. -/
namespace Talmud.InheritingAcrossTwoTribes
open Catalog

def paragraph1 : List String := ["(במדבר", "לו,", "ח)", "וכל", "בת", "יורשת", "נחלה", "ממטות", "בני", "ישראל", "היאך", "בת", "יורשת", "שני", "מטות", "אלא", "זו", "שאביה", "משבט", "אחד", "ואמה", "משבט", "אחר", "ומתו", "וירשתן"]
def paragraph2 : List String := ["ואין", "לי", "אלא", "בת", "בן", "מנין", "אמרת", "קל", "וחומר", "ומה", "בת", "שהורע", "כחה", "בנכסי", "האב", "יפה", "כחה", "בנכסי", "האם", "בן", "שיפה", "כחו", "בנכסי", "האב", "אינו", "דין", "שיפה", "כחו", "בנכסי", "האם", "וממקום", "שבאת", "מה", "להלן", "בן", "קודם", "לבת", "אף", "כאן", "בן", "קודם", "לבת"]

def words : List String := paragraph1 ++ paragraph2
abbrev twoTribes (different father mother : Bool) := different && father && mother
abbrev daughterShare (eligible son : Bool) := eligible && !son

theorem textualCase (d f m s : Bool) :
    ((words.drop 16).take 9 = ["זו", "שאביה", "משבט", "אחד", "ואמה", "משבט", "אחר", "ומתו", "וירשתן"]) ∧
    (twoTribes d (daughterShare f s) (daughterShare m s) = true ↔ d = true ∧ f = true ∧ m = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases f <;> cases m <;> cases s <;> decide

theorem consequence (m s : Bool) :
    ((words.drop 34).take 10 = ["ומה", "בת", "שהורע", "כחה", "בנכסי", "האב", "יפה", "כחה", "בנכסי", "האם"] ∧
     (words.drop 62).take 5 = ["אף", "כאן", "בן", "קודם", "לבת"]) ∧
    (daughterShare m s ≠ m ↔ m = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.InheritingAcrossTwoTribes
