import VerifiedTalmud.Catalog
/-! 45a:12. The flags record bearing arms and desecrating Shabbat. This is the general rule of the paragraph; qualifications follow in the passage. Both prohibitions are stated together in Rav’s name. -/
namespace Talmud.SiegeOnShabbat
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "נכרים", "שצרו", "על", "עיירות", "ישראל", "אין", "יוצאין", "עליהם", "בכלי", "זיינן", "ואין", "מחללין", "עליהן", "את", "השבת"]

abbrev permitted (armed sabbath : Bool) := !armed && !sabbath

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "נכרים"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 5 = ["אין", "יוצאין", "עליהם", "בכלי", "זיינן"]) ∧
    (permitted true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 5 = ["ואין", "מחללין", "עליהן", "את", "השבת"]) ∧
    (permitted a s = true ↔ a = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

end Talmud.SiegeOnShabbat
