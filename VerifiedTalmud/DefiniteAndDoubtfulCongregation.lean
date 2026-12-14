import VerifiedTalmud.Catalog
/-! 73a:2–4. The first flag marks a definite mamzer, the second the congregation of those of definite lineage. Only a definite mamzer is barred, and only from a definite congregation. Rabbi Yehuda reads “the congregation” in Numbers 15:15; for Rabbi Yosei “one statute” interrupts the passage. On the reading of verse 23:3 above, a mamzer may marry a shetuki, and so may anyone into a doubtful congregation. Rabbi Yehuda and Rabbi Yosei are the Tannaim of the mishna. -/
namespace Talmud.DefiniteAndDoubtfulCongregation
open Catalog

def paragraph2 : List String := ["ואיבעית", "אימא", "ה\"נ", "תרי", "קהלי", "נינהו", "ממזר", "בשתוקי", "ושתוקי", "בישראל", "מחד", "קהל", "נפקא", "(דברים", "כג,", "ג)", "לא", "יבא", "ממזר", "בקהל", "ה'"]
def paragraph3 : List String := ["ממזר", "ודאי", "הוא", "דלא", "יבא", "הא", "ממזר", "ספק", "יבא", "בקהל", "ודאי", "הוא", "דלא", "יבא", "הא", "בקהל", "ספק", "יבא"]
def paragraph4 : List String := ["ואיבעית", "אימא", "הני", "נמי", "תרי", "קהלי", "נינהו", "וטעמיה", "דרבי", "יהודה", "מהכא", "(במדבר", "טו,", "טו)", "הקהל", "חוקה", "אחת", "לכם", "ולגר", "הגר", "ולרבי", "יוסי", "חוקה", "אחת", "הפסיק", "הענין"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev mayEnter (definiteMamzer intoDefinite : Bool) := !(definiteMamzer && intoDefinite)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 47).take 2 = ["דרבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 59).take 2 = ["ולרבי", "יוסי"]) else
  false

theorem textualCase (d c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 21).take 9 = ["ממזר", "ודאי", "הוא", "דלא", "יבא", "הא", "ממזר", "ספק", "יבא"]) ∧
    (mayEnter d c = false ↔ (d = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 59).take 6 = ["ולרבי", "יוסי", "חוקה", "אחת", "הפסיק", "הענין"]) ∧
    (mayEnter true false = true ∧ mayEnter d false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DefiniteAndDoubtfulCongregation
