import VerifiedTalmud.Catalog
/-! 157a:13. Rav explains the case as one small passage between two houses. The flag records that the opening was stopped up, as the Mishna describes. -/
namespace Talmud.SmallPassageBetweenHouses
open Catalog

def words : List String := ["שפקקו", "את", "המאור", "בטפיח", "וקשרו", "את", "המקידה", "בגמי:", "אמר", "רב", "יהודה", "אמר", "רב", "הילקטי", "קטנה", "היתה", "בין", "שני", "בתים", "[וטומאה", "היתה", "שם]"]

abbrev passes (blocked : Bool) := !blocked

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 11).take 3 = ["אמר", "רב", "הילקטי"]) else
  false

theorem textualCase (h p : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 3 = ["בין", "שני", "בתים"]) ∧
    (h = 2 → p = h - 1 → p = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["שפקקו", "את", "המאור", "בטפיח"]) ∧
    (passes b = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SmallPassageBetweenHouses
