import VerifiedTalmud.Catalog
/-! 25b:3. A true flag marks an important woman, whom the others fear. The second answer, given by Rav Idi, applies to every woman. He is not encoded because the catalog has namesakes. -/
namespace Talmud.ImportantWomanSecluded
open Catalog

def words : List String := ["ותיפוק", "ליה", "משום", "שפיכות", "דמים", "א\"ר", "ירמיה", "באשה", "חשובה", "עסקינן", "דמירתתי", "מינה", "רב", "אידי", "אמר", "אשה", "כלי", "זיינה", "עליה"]

abbrev feared (important : Bool) := important
abbrev armed (_important : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 6).take 1 = ["ירמיה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 7).take 5 = ["באשה", "חשובה", "עסקינן", "דמירתתי", "מינה"]) ∧
    (feared i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 15).take 4 = ["אשה", "כלי", "זיינה", "עליה"]) ∧
    (feared i ≠ armed i ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ImportantWomanSecluded
