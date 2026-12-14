import VerifiedTalmud.Catalog
/-! 29b:7–8. The flags record that rabbinic education overrides the rabbinic status of a minor near adulthood, and that the son is in that year. Education does not override, so only before the son reaches the age of vows. -/
namespace Talmud.VowsForASonNearAdulthood
open Catalog

def paragraph7 : List String := ["ואיבעית", "אימא", "דכולי", "עלמא", "כדי", "לחנכו", "במצות", "ומופלא", "הסמוך", "לאיש", "דרבנן", "היא", "רבי", "סבר", "אתי", "חינוך", "דרבנן", "ודחי", "מופלא", "הסמוך", "לאיש", "דרבנן"]
def paragraph8 : List String := ["ור'", "יוסי", "בר'", "יהודה", "דאמר", "עד", "שיגיע", "לעונת", "נדרים", "קסבר", "לא", "אתי", "חינוך", "דרבנן", "ודחי", "מופלא", "הסמוך", "לאיש"]

def words : List String := paragraph7 ++ paragraph8
abbrev fatherVows (educationOverrides nearAdult : Bool) := !nearAdult || educationOverrides

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 12).take 3 = ["רבי", "סבר", "אתי"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 22).take 5 = ["ור'", "יוסי", "בר'", "יהודה", "דאמר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 12).take 6 = ["רבי", "סבר", "אתי", "חינוך", "דרבנן", "ודחי"]) ∧
    (fatherVows true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 31).take 6 = ["קסבר", "לא", "אתי", "חינוך", "דרבנן", "ודחי"]) ∧
    (fatherVows false n = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.VowsForASonNearAdulthood
