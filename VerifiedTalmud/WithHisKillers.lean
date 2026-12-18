import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 25b:4–5. A true flag means the witness claims to have killed with his own hand. The flags record the reading of the mishna and of the story. Both are read as one who was with the killers. -/
namespace Talmud.WithHisKillers
open Catalog

def paragraph4 : List String := ["הרגתיו", "כו'", "הרגנוהו", "תנשא", "כו':", "מאי", "שנא", "הרגתיו", "ומאי", "שנא", "הרגנוהו", "אמר", "רב", "יהודה", "באומר", "אני", "הייתי", "עם", "הורגיו"]
def paragraph5 : List String := ["והתניא", "אמרו", "לו", "לרבי", "יהודה", "מעשה", "בלסטים", "אחד", "שיצא", "ליהרג", "במגיזת", "קפוטקיא", "ואמר", "להם", "לכו", "אמרו", "לה", "לאשת", "שמעון", "בן", "כהן", "אני", "הרגתי", "את", "בעלה", "בכניסתי", "ללוד", "ואמרי", "לה", "בכניסתו", "ללוד", "והשיאו", "את", "אשתו", "אמר", "להם", "משם", "ראיה", "באומר", "אני", "הייתי", "עם", "הורגיו"]

def words : List String := paragraph4 ++ paragraph5
abbrev accepted (ownHand : Bool) := !ownHand

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 11).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 22).take 2 = ["לרבי", "יהודה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «shimon-ben-kohen-yevamot-25b» then decide ((paragraph5.drop 18).take 3 = ["שמעון", "בן", "כהן"]) else
  false

theorem textualCase (h : Bool) :
    (participant «shimon-ben-kohen-yevamot-25b» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 5 = ["באומר", "אני", "הייתי", "עם", "הורגיו"]) ∧
    (accepted h = true ↔ h = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (m s : Bool) :
    (participant «shimon-ben-kohen-yevamot-25b» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 55).take 7 = ["משם", "ראיה", "באומר", "אני", "הייתי", "עם", "הורגיו"]) ∧
    ((m = false ∧ s = false) → accepted m = accepted s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.WithHisKillers
