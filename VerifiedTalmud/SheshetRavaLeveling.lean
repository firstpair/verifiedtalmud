import VerifiedTalmud.Catalog
/-! 73b:5. Use true for building and false for plowing in these two constructive cases. Removing a mound and filling a hollow produce the same classification in a fixed location. Compare two independently chosen operations. Agreement on category holds exactly for agreement on house versus field. -/
namespace Talmud.SheshetRavaLeveling
open Catalog

def words : List String := ["והחורש:", "תנא", "החורש", "והחופר", "והחורץ", "כולן", "מלאכה", "אחת", "הן", "אמר", "רב", "ששת", "היתה", "לו", "גבשושית", "ונטלה", "בבית", "חייב", "משום", "בונה", "בשדה", "חייב", "משום", "חורש", "אמר", "רבא", "היתה", "לו", "גומא", "וטממה", "בבית", "חייב", "משום", "בונה", "בשדה", "משום", "חורש"]

def building (mound house : Bool) := if mound then house else house

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 11).take 1 = ["ששת"]) else
  if p = «rava» then decide ((words.drop 25).take 1 = ["רבא"]) else
  false

theorem textualCase (house : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 6 = ["רב", "ששת", "היתה", "לו", "גבשושית", "ונטלה"] ∧
     (words.drop 24).take 6 = ["אמר", "רבא", "היתה", "לו", "גומא", "וטממה"]) ∧
    (building true house = building false house) := by
  refine ⟨by decide, ?_⟩
  cases house <;> decide

theorem consequence (a b x y : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 8 = ["בבית", "חייב", "משום", "בונה", "בשדה", "חייב", "משום", "חורש"] ∧
     (words.drop 30).take 7 = ["בבית", "חייב", "משום", "בונה", "בשדה", "משום", "חורש"]) ∧
    (building a x = building b y ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases x <;> cases y <;> decide

end Talmud.SheshetRavaLeveling
