import VerifiedTalmud.Catalog
/-! 29b:13. All three derived their views from one verse. “I will cause her mirth to cease, her festival, her new moon and her Shabbat”: one term for each of the three views, the new moon for the one who counts from the New Moon until the fast. -/
namespace Talmud.ThreeTannaimOneVerse
open Catalog

def words : List String := ["אמר", "ר'", "יוחנן", "ושלשתן", "מקרא", "אחד", "דרשו", "דכתיב", "(הושע", "ב,", "יג)", "והשבתי", "כל", "משושה", "חגה", "חדשה", "ושבתה", "מאן", "דאמר", "מר\"ח", "ועד", "התענית"]

abbrev verseTerms : List String := ["her festival", "her new moon", "her Shabbat"]
abbrev sameSource (tannaim verses : Nat) : Bool := tannaim == 3 && verses == 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["אמר", "ר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["ושלשתן", "מקרא", "אחד", "דרשו"]) ∧
    (sameSource 3 1 = true ∧ sameSource 3 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 6 = ["והשבתי", "כל", "משושה", "חגה", "חדשה", "ושבתה"]) ∧
    (verseTerms.length = 3 ∧ "her new moon" ∈ verseTerms) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeTannaimOneVerse
