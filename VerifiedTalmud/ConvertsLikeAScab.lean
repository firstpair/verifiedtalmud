import VerifiedTalmud.Catalog
/-! 70b:15. The first flag marks the shared root ספח, the second the verse about converts. Converts are as hard for Israel as a scab. Here it says “they shall join” (ונספחו) and there “a scab” (ספחת); both flags hold, so the analogy applies. -/
namespace Talmud.ConvertsLikeAScab
open Catalog

def words : List String := ["אמר", "רבי", "חלבו", "קשים", "גרים", "לישראל", "כספחת", "שנאמר", "(ישעיהו", "יד,", "א)", "ונלוה", "הגר", "עליהם", "ונספחו", "על", "בית", "יעקב", "כתיב", "הכא", "ונספחו", "וכתיב", "התם", "(ויקרא", "יד,", "נו)", "לשאת", "ולספחת"]

abbrev linked (sameRoot verseHere : Bool) : Bool := sameRoot && verseHere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((words.drop 1).take 2 = ["רבי", "חלבו"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-helbo» = true ∧
     (words.drop 3).take 4 = ["קשים", "גרים", "לישראל", "כספחת"]) ∧
    (linked true true = true ∧ linked false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rabbi-helbo» = true ∧
     (words.drop 18).take 5 = ["כתיב", "הכא", "ונספחו", "וכתיב", "התם"]) ∧
    (linked true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvertsLikeAScab
