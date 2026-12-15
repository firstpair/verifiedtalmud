import VerifiedTalmud.Catalog
/-! 75a:21. True denotes the meat provision and false denotes bread. Track only the criticism explicitly made in this paragraph. No general judgment about evening gifts is implied. -/
namespace Talmud.MeatAtEveningAndBreadAtMorning
open Catalog

def words : List String := ["(שמות", "טז,", "ח)", "ויאמר", "משה", "בתת", "ה'", "לכם", "בערב", "בשר", "לאכול", "ולחם", "בבקר", "לשבוע", "תנא", "משמיה", "דר'", "יהושע", "בן", "קרחה", "בשר", "ששאלו", "שלא", "כהוגן", "ניתן", "להם", "שלא", "כהוגן"]

inductive Time where | morning | evening deriving DecidableEq
abbrev delivery (meat : Bool) := if meat then Time.evening else Time.morning
abbrev criticized (meat : Bool) := meat

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 4).take 1 = ["משה"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 17).take 3 = ["יהושע", "בן", "קרחה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 8).take 6 = ["בערב", "בשר", "לאכול", "ולחם", "בבקר", "לשבוע"]) ∧
    (delivery true = .evening ∧ delivery false = .morning) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «moses» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 20).take 8 = ["בשר", "ששאלו", "שלא", "כהוגן", "ניתן", "להם", "שלא", "כהוגן"]) ∧
    (criticized m = true ↔ delivery m = .evening) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MeatAtEveningAndBreadAtMorning
