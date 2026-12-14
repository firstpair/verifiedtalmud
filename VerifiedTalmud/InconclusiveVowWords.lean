import VerifiedTalmud.Catalog
/-! 5b:3–5. The question is why Shmuel reads the Mishnah as Rabbi Yehuda. A conclusive intimation binds either way. A true second flag selects Abaye’s view. Rabbi Idi, whose explanation Rava cites, has namesakes and is not modeled. -/
namespace Talmud.InconclusiveVowWords
open Catalog

def paragraph3 : List String := ["אמאי", "דחיק", "שמואל", "לאוקומה", "למתני'", "כרבי", "יהודה", "לוקמה", "כרבנן", "אע''ג", "דאין", "ידים", "מוכיחות"]
def paragraph4 : List String := ["אמר", "רבא", "מתני'", "קשיתיה", "אמאי", "תאני", "שאני", "אוכל", "לך", "שאני", "טועם", "לך", "ליתני", "שאני", "אוכל", "שאני", "טועם", "ש''מ", "בעינן", "ידים", "מוכיחות"]
def paragraph5 : List String := ["איתמר", "ידים", "שאין", "מוכיחות", "אביי", "אמר", "הוויין", "ידים", "ורבא", "אמר", "לא", "הוויין", "ידים", "אמר", "רבא", "רבי", "אידי", "אסברה", "לי", "אמר", "קרא", "(במדבר", "ו", "ב)", "נזיר", "להזיר", "לי''י", "מקיש", "ידות", "נזירות", "לנזירות", "מה", "נזירות", "בהפלאה", "אף", "ידות", "נזירות", "בהפלאה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev vowBinds (conclusive likeAbaye : Bool) := conclusive || likeAbaye

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 2 = ["דחיק", "שמואל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 2 = ["כרבי", "יהודה"]) else
  if p = «rava» then decide ((words.drop 42).take 3 = ["ורבא", "אמר", "לא"]) else
  if p = «abaye» then decide ((words.drop 38).take 3 = ["אביי", "אמר", "הוויין"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 3 = ["דאין", "ידים", "מוכיחות"]) ∧
    (vowBinds true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 38).take 9 = ["אביי", "אמר", "הוויין", "ידים", "ורבא", "אמר", "לא", "הוויין", "ידים"]) ∧
    (vowBinds false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.InconclusiveVowWords
