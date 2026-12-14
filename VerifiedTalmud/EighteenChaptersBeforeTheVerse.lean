import VerifiedTalmud.Catalog
/-! 9b:26–28. David said the verse after eighteen chapters, so it is placed after as many blessings. The first two psalms count as one chapter. Rabbi Yehuda son of Rabbi Shimon ben Pazi, who gives the reason, has no catalog entry. -/
namespace Talmud.EighteenChaptersBeforeTheVerse
open Catalog

def paragraph26 : List String := ["א\"ר", "יהודה", "בריה", "דר'", "שמעון", "בן", "פזי", "הואיל", "ולא", "אמרו", "דוד", "אלא", "לאחר", "י\"ח", "פרשיות", "לפיכך", "תקינו", "רבנן", "לאחר", "י\"ח", "ברכות."]
def paragraph27 : List String := ["הני", "י\"ח", "י\"ט", "הויין"]
def paragraph28 : List String := ["אשרי", "האיש", "ולמה", "רגשו", "גוים", "חדא", "פרשה", "היא"]

def words : List String := paragraph26 ++ paragraph27 ++ paragraph28
def chapters (firstTwoJoined : Bool) (counted : Nat) : Nat := if firstTwoJoined then counted - 1 else counted
abbrev placedAfter (chaptersBefore blessings : Nat) : Bool := chaptersBefore == blessings

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 9).take 2 = ["אמרו", "דוד"]) else
  false

theorem textualCase  :
    (inPassage «king-david» = true ∧
     (words.drop 7).take 6 = ["הואיל", "ולא", "אמרו", "דוד", "אלא", "לאחר"]) ∧
    (placedAfter 18 18 = true ∧ placedAfter 19 18 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-david» = true ∧
     (words.drop 25).take 8 = ["אשרי", "האיש", "ולמה", "רגשו", "גוים", "חדא", "פרשה", "היא"]) ∧
    (chapters true 19 = 18 ∧ placedAfter (chapters true 19) 18 = true ∧ placedAfter (chapters false 19) 18 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EighteenChaptersBeforeTheVerse
