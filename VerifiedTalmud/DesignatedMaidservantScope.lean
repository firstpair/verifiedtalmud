import VerifiedTalmud.Catalog
/-! 11a:8. The flags record the status of designated maidservant and prior intercourse. Other conditions of the law are held fixed. The verse is read as adding a condition to the status. -/
namespace Talmud.DesignatedMaidservantScope
open Catalog

def words : List String := ["א\"ר", "יצחק", "לעולם", "אינו", "חייב", "אלא", "על", "שפחה", "בעולה", "בלבד", "שנאמר", "והיא", "שפחה", "נחרפת", "לאיש", "ומאי", "משמע", "דהאי", "נחרפת", "לישנא", "דשנויי", "הוא", "דכתיב", "(שמואל", "ב", "יז,", "יט)", "ותשטח", "עליו", "הריפות", "ואב\"א", "(משלי", "כז,", "כב)", "אם", "תכתוש", "האויל", "במכתש", "בתוך", "הריפות", "בעלי"]

abbrev liable (maidservant nonvirgin : Bool) := maidservant && nonvirgin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 1 = ["יצחק"]) else
  false

theorem textualCase (m n : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 2).take 8 = ["לעולם", "אינו", "חייב", "אלא", "על", "שפחה", "בעולה", "בלבד"]) ∧
    (liable m n = true ↔ m = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 11).take 4 = ["והיא", "שפחה", "נחרפת", "לאיש"]) ∧
    (liable true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.DesignatedMaidservantScope
