import VerifiedTalmud.Catalog
/-! 21a:9. A true flag marks the time after Solomon. The handles stand for his added safeguards. Compare any two times classified only as before or after Solomon. -/
namespace Talmud.SolomonHandles
open Catalog

def words : List String := ["רב", "יהודה", "אמר", "מהכא", "(קהלת", "יב,", "ט)", "ואזן", "וחקר", "תקן", "משלים", "הרבה", "ואמר", "עולא", "א\"ר", "אלעזר", "קודם", "שבא", "שלמה", "היתה", "תורה", "דומה", "לכפיפה", "שאין", "לה", "אזנים", "עד", "שבא", "שלמה", "ועשה", "לה", "אזנים"]

abbrev hasHandles (afterSolomon : Bool) := afterSolomon

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["רב", "יהודה", "אמר"]) else
  if p = «ulla» then decide ((words.drop 13).take 1 = ["עולא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 15).take 1 = ["אלעזר"]) else
  if p = «king-solomon» then decide ((words.drop 18).take 1 = ["שלמה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 16).take 10 = ["קודם", "שבא", "שלמה", "היתה", "תורה", "דומה", "לכפיפה", "שאין", "לה", "אזנים"]) ∧
    (hasHandles a = false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 26).take 6 = ["עד", "שבא", "שלמה", "ועשה", "לה", "אזנים"]) ∧
    (hasHandles a ≠ hasHandles b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SolomonHandles
