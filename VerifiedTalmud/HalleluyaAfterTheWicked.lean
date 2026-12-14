import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 9b:29–30. Rabbi Yehuda son of Rabbi Shimon ben Pazi says David said it only on seeing the downfall of the wicked. The flags mark that downfall and the end of the chapter. Counted separately the chapters up to that verse are one hundred and four, so “Happy is the man” and “Why do the nations rage” must be one chapter. -/
namespace Talmud.HalleluyaAfterTheWicked
open Catalog

def paragraph29 : List String := ["דאמר", "ר'", "יהודה", "בריה", "דרבי", "שמעון", "בן", "פזי", "ק\"ג", "פרשיות", "אמר", "דוד", "ולא", "אמר", "הללויה", "עד", "שראה", "במפלתן", "של", "רשעים", "שנאמר", "(תהלים", "קד,", "לה)", "יתמו", "חטאים", "מן", "הארץ", "ורשעים", "עוד", "אינם", "ברכי", "נפשי", "את", "ה'", "הללויה."]
def paragraph30 : List String := ["הני", "ק\"ג", "ק\"ד", "הויין", "אלא", "שמע", "מינה", "אשרי", "האיש", "ולמה", "רגשו", "גוים", "חדא", "פרשה", "היא"]

def words : List String := paragraph29 ++ paragraph30
abbrev chaptersCounted : Nat := 104
abbrev joined : Nat := 1
abbrev saysHalleluya (sawDownfall chapterEnds : Bool) := sawDownfall && chapterEnds

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» then decide ((words.drop 1).take 7 = ["ר'", "יהודה", "בריה", "דרבי", "שמעון", "בן", "פזי"]) else
  if p = «king-david» then decide ((words.drop 10).take 2 = ["אמר", "דוד"]) else
  false

theorem textualCase (s c : Bool) :
    (inPassage «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 12).take 8 = ["ולא", "אמר", "הללויה", "עד", "שראה", "במפלתן", "של", "רשעים"]) ∧
    (saysHalleluya s c = true ↔ (s = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence (c : Nat) :
    (inPassage «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 43).take 8 = ["אשרי", "האיש", "ולמה", "רגשו", "גוים", "חדא", "פרשה", "היא"]) ∧
    (c = chaptersCounted - joined → c = 103) := by
  refine ⟨by decide, ?_⟩
  unfold chaptersCounted joined
  omega

end Talmud.HalleluyaAfterTheWicked
