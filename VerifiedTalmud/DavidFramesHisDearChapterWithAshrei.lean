import VerifiedTalmud.Catalog
/-! 10a:1. A chapter dear to David opens and closes with “happy is”; flags: it opens with it, it closes with it. It opens at Psalms 1:1 and closes at Psalms 2:12, so Psalms 1 and 2 are counted as one chapter, framed at both ends. -/
namespace Talmud.DavidFramesHisDearChapterWithAshrei
open Catalog

def words : List String := ["כל", "פרשה", "שהיתה", "חביבה", "על", "דוד", "פתח", "בה", "באשרי", "וסיים", "בה", "באשרי", "פתח", "באשרי", "דכתיב", "(תהלים", "א,", "א)", "אשרי", "האיש", "וסיים", "באשרי", "דכתיב", "(תהלים", "ב,", "יב)", "אשרי", "כל", "חוסי", "בו:"]

abbrev framedByAshrei (dear opens closes : Bool) : Bool := !dear || (opens && closes)
abbrev chapterOf (psalm : Nat) : Nat := if psalm ≤ 2 then 1 else psalm - 1

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 5).take 1 = ["דוד"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 0).take 12 = ["כל", "פרשה", "שהיתה", "חביבה", "על", "דוד", "פתח", "בה", "באשרי", "וסיים", "בה", "באשרי"]) ∧
    (framedByAshrei true a b = (a && b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «king-david» = true ∧
     (words.drop 20).take 3 = ["וסיים", "באשרי", "דכתיב"]) ∧
    (chapterOf 1 = chapterOf 2 ∧ framedByAshrei true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DavidFramesHisDearChapterWithAshrei
