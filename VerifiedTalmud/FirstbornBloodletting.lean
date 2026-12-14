import VerifiedTalmud.Catalog
/-! 33b:13. A true flag means the firstborn would die if left alone. A true flag marks a direct act, a false flag indirect causation. The passage aligns the other case with Rabbi Yehoshua. -/
namespace Talmud.FirstbornBloodletting
open Catalog

def words : List String := ["ועד", "כאן", "לא", "קאמרי", "רבנן", "הכא", "דאי", "שביק", "ליה", "מיית", "אבל", "התם", "שמא", "יבא", "אליהו", "ויטהרנה", "כר'", "אליעזר", "סבירא", "להו", "ועד", "כאן", "לא", "קאמר", "ר'", "יהודה", "הכא", "דקא", "עביד", "בידים", "אבל", "התם", "דגרמא", "כרבי", "יהושע", "ס\"ל"]

abbrev permits (dies : Bool) := dies
abbrev forbids (direct : Bool) := direct

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 1 = ["אליעזר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 25).take 1 = ["יהודה"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 34).take 1 = ["יהושע"]) else
  if p = «elijah» then decide ((words.drop 14).take 1 = ["אליהו"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 6).take 4 = ["דאי", "שביק", "ליה", "מיית"]) ∧
    (permits d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 27).take 3 = ["דקא", "עביד", "בידים"] ∧
     (words.drop 32).take 1 = ["דגרמא"]) ∧
    (forbids a ≠ forbids b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FirstbornBloodletting
