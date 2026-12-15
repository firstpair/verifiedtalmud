import VerifiedTalmud.Catalog
/-! 153b:3–4. One version gives it to the deaf-mute, because the minor will mature and should not be accustomed to desecration; the other gives it to the minor, lest the deaf-mute be mistaken for a competent adult. The first flag is that the minor will mature; the second that the deaf-mute may be mistaken for an adult. One carries the purse less than four cubits at a time, so no single carrying covers four cubits in the public domain. The number is the cubits carried in one stretch. -/
namespace Talmud.CarryingLessThanFourCubitsAtATime
open Catalog

def paragraph3 : List String := ["מאי", "לחרש", "יהיב", "ליה", "דקטן", "אתי", "לכלל", "דעת", "או", "דילמא", "לקטן", "יהיב", "ליה", "דחרש", "אתי", "לאחלופי", "בגדול", "פיקח", "איכא", "דאמרי", "לחרש", "יהיב", "ליה", "איכא", "דאמרי", "לקטן", "יהיב", "ליה"]
def paragraph4 : List String := ["אין", "שם", "לא", "נכרי", "ולא", "חמור", "ולא", "חרש", "ולא", "שוטה", "ולא", "קטן", "מאי", "אמר", "רבי", "יצחק", "עוד", "אחרת", "היתה", "ולא", "רצו", "חכמים", "לגלותה", "מאי", "עוד", "אחרת", "היתה", "מוליכו", "פחות", "פחות", "מד'", "אמות", "אמאי", "לא", "רצו", "חכמים", "לגלותה", "משום", "(משלי", "כה,", "ב)", "כבוד", "אלהים", "הסתר", "דבר", "וכבוד", "מלכים", "חקור", "דבר", "והכא", "מאי", "כבוד", "אלהים", "איכא", "דילמא", "אתי", "לאתויי", "ד'", "אמות", "ברה\"ר"]

def words : List String := paragraph3 ++ paragraph4
abbrev preferDeaf (minorWillMature deafMistaken : Bool) : Bool := minorWillMature && !deafMistaken
abbrev fullCarry (cubits : Nat) : Bool := decide (4 ≤ cubits)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 41).take 3 = ["אמר", "רבי", "יצחק"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 18).take 5 = ["איכא", "דאמרי", "לחרש", "יהיב", "ליה"]) ∧
    (preferDeaf true false = true ∧ preferDeaf m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (c : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 44).take 7 = ["עוד", "אחרת", "היתה", "ולא", "רצו", "חכמים", "לגלותה"]) ∧
    (c < 4 → fullCarry c = false) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [fullCarry]
  omega

end Talmud.CarryingLessThanFourCubitsAtATime
