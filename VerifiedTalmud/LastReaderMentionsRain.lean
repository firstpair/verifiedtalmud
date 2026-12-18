import VerifiedTalmud.Catalog
/-! 2a:3. The flags say whether it is Sukkot and whether the reader is the later one. The first reader. -/
namespace Talmud.LastReaderMentionsRain
open Catalog

def words : List String := ["אין", "שואלין", "את", "הגשמים", "אלא", "סמוך", "לגשמים", "ר'", "יהודה", "אומר", "העובר", "לפני", "התיבה", "ביו\"ט", "האחרון", "של", "חג", "האחרון", "מזכיר", "הראשון", "אינו", "מזכיר", "ביו\"ט", "הראשון", "של", "פסח", "הראשון", "מזכיר", "האחרון", "אינו", "מזכיר"]

abbrev mentions2841 (sukkot last : Bool) : Bool := sukkot == last

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 12 = ["העובר", "לפני", "התיבה", "ביו\"ט", "האחרון", "של", "חג", "האחרון", "מזכיר", "הראשון", "אינו", "מזכיר"]) ∧
    (mentions2841 true true = true ∧ mentions2841 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 9 = ["ביו\"ט", "הראשון", "של", "פסח", "הראשון", "מזכיר", "האחרון", "אינו", "מזכיר"]) ∧
    (mentions2841 false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LastReaderMentionsRain
