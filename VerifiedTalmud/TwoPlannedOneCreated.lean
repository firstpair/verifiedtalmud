import VerifiedTalmud.Catalog
/-! 8a:9. Count the humans first intended and the one finally created. A count that follows either the plan or the act takes exactly one of the two values. -/
namespace Talmud.TwoPlannedOneCreated
open Catalog

def words : List String := ["לא", "דכ\"ע", "חדא", "יצירה", "הואי", "מ\"ס", "בתר", "מחשבה", "אזלינן", "ומ\"ס", "בתר", "מעשה", "אזלינן", "כי", "הא", "דרב", "יהודה", "רמי", "כתיב", "(בראשית", "א,", "כז)", "ויברא", "אלהים", "את", "האדם", "בצלמו", "וכתיב", "(בראשית", "ה,", "ב)", "זכר", "ונקבה", "בראם", "הא", "כיצד", "בתחלה", "עלה", "במחשבה", "לבראות", "שנים", "ולבסוף", "נברא", "אחד"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 15).take 2 = ["דרב", "יהודה"]) else
  false

theorem textualCase (p m : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 36).take 8 = ["בתחלה", "עלה", "במחשבה", "לבראות", "שנים", "ולבסוף", "נברא", "אחד"]) ∧
    (p = 2 → m = 1 → p - m = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p m c : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 3 = ["בתר", "מחשבה", "אזלינן"] ∧
     (words.drop 10).take 3 = ["בתר", "מעשה", "אזלינן"]) ∧
    (p = 2 → m = 1 → (c = p ∨ c = m) → (c = 2 ↔ c ≠ 1)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoPlannedOneCreated
