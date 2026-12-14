import VerifiedTalmud.Catalog
/-! 36b:15. A true flag marks a sum stated in the Torah, a false flag one fixed by the Sages. The rule of Rav Yehuda in Rav’s name has only these two classes. -/
namespace Talmud.TyrianAndProvincialSilver
open Catalog

def words : List String := ["מאי", "הוי", "עלה", "פשטוה", "מהא", "דאמר", "רב", "יהודה", "אמר", "רב", "כל", "כסף", "האמור", "בתורה", "כסף", "צורי", "ושל", "דבריהם", "כסף", "מדינה"]

abbrev tyrian (biblical : Bool) := biblical

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 7).take 3 = ["יהודה", "אמר", "רב"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 6 = ["כל", "כסף", "האמור", "בתורה", "כסף", "צורי"]) ∧
    (tyrian b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 4 = ["ושל", "דבריהם", "כסף", "מדינה"]) ∧
    (tyrian a ≠ tyrian b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TyrianAndProvincialSilver
