import VerifiedTalmud.Catalog
/-! 66a:15–16. Each group has two witnesses. A true flag records that a maidservant was brought in her place, so both reports can stand. Rav Aḥa bar Rav Minyomi and Rabbi Yitzḥak, who are cited, are not named in the model. -/
namespace Talmud.TwoAgainstTwoOrSubstitute
open Catalog

def paragraph15 : List String := ["ורבא", "לעולם", "תרי", "ותרי", "וכדאמר", "רב", "אחא", "בר", "רב", "מניומי", "בעדי", "הזמה", "הכא", "נמי", "בעדי", "הזמה"]
def paragraph16 : List String := ["ואיבעית", "אימא", "כדרבי", "יצחק", "דאמר", "רבי", "יצחק", "שפחה", "הכניסו", "תחתיה"]

def words : List String := paragraph15 ++ paragraph16
abbrev conflict (substituted : Bool) := !substituted

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ורבא", "לעולם"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["ורבא", "לעולם", "תרי", "ותרי"]) ∧
    (a = 2 → b = 2 → a = b ∧ a + b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 23).take 3 = ["שפחה", "הכניסו", "תחתיה"]) ∧
    (conflict s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoAgainstTwoOrSubstitute
