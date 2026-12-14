import VerifiedTalmud.Catalog
/-! 17b:11. A true flag means impurity conveyed by liquids to vessels is biblical. The objection says the two sources would then be alike. Shmuel resolves the objection by a retraction. Compare two positions on the single question modeled. -/
namespace Talmud.YehudaRetraction
open Catalog

def words : List String := ["ואי", "סלקא", "דעתך", "טומאת", "משקין", "לטמא", "כלים", "דאורייתא", "מה", "לי", "נטמא", "מחמת", "משקין", "מה", "לי", "נטמא", "מחמת", "שרץ", "אמר", "רב", "יהודה", "אמר", "שמואל", "חזר", "בו", "ר'", "יהודה"]

abbrev distinct (biblical : Bool) := !biblical

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 18).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 1 = ["שמואל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 3 = ["בו", "ר'", "יהודה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 10 = ["מה", "לי", "נטמא", "מחמת", "משקין", "מה", "לי", "נטמא", "מחמת", "שרץ"]) ∧
    (distinct b = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 4 = ["חזר", "בו", "ר'", "יהודה"]) ∧
    (distinct a ≠ distinct b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YehudaRetraction
