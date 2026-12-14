import VerifiedTalmud.Catalog
/-! 119b:16. Restrict the comparison to the two offerings at a private altar. Use Rav Sheshet’s two implications and the reported exclusion of a meal offering. -/
namespace Talmud.PlatformBirdsAndMeal
open Catalog

def words : List String := ["רבי", "יהודה", "אומר", "אין", "מנחה", "בבמה:", "אמר", "רב", "ששת", "לדברי", "האומר", "יש", "מנחה", "בבמה", "יש", "עופות", "בבמה", "לדברי", "האומר", "אין", "מנחה", "בבמה", "אין", "עופות", "בבמה"]

abbrev consistent (meal bird : Bool) := (meal = true → bird = true) ∧ (meal = false → bird = false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  if p = «rav-sheshet» then decide ((words.drop 8).take 1 = ["ששת"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 11).take 6 = ["יש", "מנחה", "בבמה", "יש", "עופות", "בבמה"] ∧
     (words.drop 19).take 6 = ["אין", "מנחה", "בבמה", "אין", "עופות", "בבמה"]) ∧
    (consistent a b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 6 = ["רבי", "יהודה", "אומר", "אין", "מנחה", "בבמה:"]) ∧
    (consistent false b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PlatformBirdsAndMeal
