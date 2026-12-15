import VerifiedTalmud.Catalog
/-! 41b:7–8. If Rabbi Yishmael is certain that a hermaphrodite is a male firstborn, a verse is needed to exclude it; a verse is not needed to exclude a mere doubt. The flags mark certainty that it is male and doubt. Two verses are written for the firstborn, “the male” and “the males”, enough to exclude two kinds; one verse would not suffice. -/
namespace Talmud.TwoVersesForTheFirstbornMale
open Catalog

def paragraph7 : List String := ["אלא", "פשיטא", "ר'", "ישמעאל", "ואי", "אמרת", "בשלמא", "רבי", "ישמעאל", "מיפשט", "פשיטא", "ליה", "היינו", "דאיצטריך", "קרא", "למעוטי", "אלא", "אי", "אמרת", "מספקא", "ליה", "אצטריך", "קרא", "למעוטי", "ספיקא"]
def paragraph8 : List String := ["לעולם", "רבנן", "בתראי", "וגבי", "בכור", "תרתי", "קראי", "כתיב", "הזכר", "והזכרים:"]

def words : List String := paragraph7 ++ paragraph8
abbrev verseNeeded (obviousMale doubtful : Bool) : Bool := obviousMale && !doubtful
abbrev excludes (verses kinds : Nat) : Bool := decide (kinds ≤ verses)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 7).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 8 = ["ואי", "אמרת", "בשלמא", "רבי", "ישמעאל", "מיפשט", "פשיטא", "ליה"]) ∧
    (verseNeeded true false = true ∧ verseNeeded false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 28).take 5 = ["וגבי", "בכור", "תרתי", "קראי", "כתיב"]) ∧
    (excludes 2 2 = true ∧ excludes 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoVersesForTheFirstbornMale
