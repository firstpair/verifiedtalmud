import VerifiedTalmud.Catalog
/-! 99b:7. A true flag means the wall serves as a partition creating a private domain beside it. The parallel statements rule liability for an object thrown onto such a wall. Its width is set aside, as in the case. -/
namespace Talmud.WallPartitionForItself
open Catalog

def words : List String := ["אמר", "עולא", "קל", "וחומר", "לאחרים", "עושה", "מחיצה", "לעצמו", "לא", "כ\"ש", "איתמר", "נמי", "א\"ר", "חייא", "בר", "אשי", "אמר", "רב", "וכן", "א\"ר", "יצחק", "א\"ר", "יוחנן", "כותל", "ברה\"ר", "גבוה", "י'", "ואינו", "רחב", "ארבע", "ומוקף", "לכרמלית", "ועשאו", "רה\"י", "הזורק", "ונח", "על", "גביו", "חייב", "לאחרים", "עושה", "מחיצה", "לעצמו", "לא", "כ\"ש"]

abbrev privateTop (enclosesOthers : Bool) := enclosesOthers

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 13).take 3 = ["חייא", "בר", "אשי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     (words.drop 4).take 5 = ["לאחרים", "עושה", "מחיצה", "לעצמו", "לא"]) ∧
    (privateTop e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     (words.drop 34).take 5 = ["הזורק", "ונח", "על", "גביו", "חייב"]) ∧
    (privateTop a = privateTop b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WallPartitionForItself
