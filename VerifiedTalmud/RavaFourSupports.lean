import VerifiedTalmud.Catalog
/-! 93a:6. Assume a minimum number of supports and stability with four. Removing one defeats support exactly at threshold four. This isolates the physical distinction from Rabbi Shimon’s separate ruling. The stated contrast forces the bed to have a strictly higher minimum support count in this threshold model. -/
namespace Talmud.RavaFourSupports
open Catalog

def words : List String := ["אמר", "רב", "זביד", "משמיה", "דרבא", "אף", "אנן", "נמי", "תנינא", "היה", "יושב", "על", "גבי", "המטה", "וארבע", "טליות", "תחת", "רגלי", "המטה", "טמאות", "מפני", "שאינה", "יכולה", "לעמוד", "על", "שלש", "ור'", "שמעון", "מטהר", "היה", "רוכב", "על", "גבי", "בהמה", "וד'", "טליות", "תחת", "רגלי", "הבהמה", "טהורות", "מפני", "שיכולה", "לעמוד", "על", "ג'", "ואמאי", "הא", "קמסייע", "בהדי", "הדדי", "לאו", "משום", "דאמרינן", "מסייע", "אין", "בו", "ממש"]

def necessary (threshold : Nat) := threshold ≤ 4 ∧ 3 < threshold

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["דרבא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 27).take 1 = ["שמעון"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 2 = ["משמיה", "דרבא"] ∧
     (words.drop 20).take 6 = ["מפני", "שאינה", "יכולה", "לעמוד", "על", "שלש"] ∧
     (words.drop 40).take 5 = ["מפני", "שיכולה", "לעמוד", "על", "ג'"]) ∧
    (necessary t ↔ t = 4) := by
  refine ⟨by decide, ?_⟩
  unfold necessary
  omega

theorem consequence (bed animal : Nat) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 5 = ["וארבע", "טליות", "תחת", "רגלי", "המטה"] ∧
     (words.drop 35).take 4 = ["טליות", "תחת", "רגלי", "הבהמה"]) ∧
    (necessary bed → animal ≤ 3 → animal < bed) := by
  refine ⟨by decide, ?_⟩
  unfold necessary
  omega

end Talmud.RavaFourSupports
