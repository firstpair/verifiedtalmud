import VerifiedTalmud.Catalog
/-! 73b:6–7. A true flag means the question asked specifically about winning or losing, as in the last inquiry before Phinehas. Code protruding letters as true and joining letters as false. -/
namespace Talmud.ProtrudingOrJoining
open Catalog

def paragraph6 : List String := ["הם", "שלא", "ביחנו", "אם", "לנצח", "אם", "להנצח", "ובאחרונה", "שביחנו", "הסכימו", "שנאמר", "(שופטים", "כ,", "כח)", "ופנחס", "בן", "אלעזר", "בן", "אהרן", "עומד", "לפניו", "בימים", "ההם", "לאמר", "האוסיף", "עוד", "לצאת", "למלחמה", "עם", "בני", "בנימין", "אחי", "אם", "אחדל", "ויאמר", "ה'", "עלו", "כי", "מחר", "אתננו", "בידך"]
def paragraph7 : List String := ["כיצד", "נעשית", "רבי", "יוחנן", "אומר", "בולטות", "ריש", "לקיש", "אומר", "מצטרפות"]

def words : List String := paragraph6 ++ paragraph7
abbrev assured (specified : Bool) := specified
abbrev yohananView (_l : Bool) := true
abbrev lakishView (_l : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «pinchas» then decide ((words.drop 14).take 1 = ["ופנחס"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 44).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 47).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «pinchas» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 1).take 6 = ["שלא", "ביחנו", "אם", "לנצח", "אם", "להנצח"]) ∧
    (assured s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «pinchas» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 43).take 7 = ["רבי", "יוחנן", "אומר", "בולטות", "ריש", "לקיש", "אומר"]) ∧
    (yohananView l ≠ lakishView l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ProtrudingOrJoining
