import VerifiedTalmud.Catalog
/-! 33b:1–2. Count at most one occasion per period as in the initial statement. Fix a due occasion within the limited schedule. Track the opportunity to spare the student under Rabbi Shimon ben Elazar’s teaching. -/
namespace Talmud.MorningAndEveningWithoutBurden
open Catalog

def paragraph1 : List String := ["אין", "תלמיד", "חכם", "רשאי", "לעמוד", "מפני", "רבו", "אלא", "שחרית", "וערבית", "כדי", "שלא", "יהיה", "כבודו", "מרובה", "מכבוד", "שמים", "מיתיבי", "ר'", "שמעון", "בן", "אלעזר", "אומר", "מנין", "לזקן", "שלא", "יטריח", "ת\"ל", "זקן", "ויראת"]
def paragraph2 : List String := ["ואי", "אמרת", "שחרית", "וערבית", "בלבד", "אמאי", "לא", "ניטרח", "חיובא", "הוא", "אלא", "לאו", "כולי", "יומא", "לא", "לעולם", "שחרית", "וערבית", "בלבד", "ואפ\"ה", "כמה", "דאפשר", "ליה", "לא", "ניטרח"]

def words : List String := paragraph1 ++ paragraph2
abbrev opportunities (morning evening : Bool) := morning.toNat + evening.toNat
abbrev avoidableBurden (due avoidable : Bool) := due && avoidable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 19).take 3 = ["שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (m e : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 0).take 10 = ["אין", "תלמיד", "חכם", "רשאי", "לעמוד", "מפני", "רבו", "אלא", "שחרית", "וערבית"]) ∧
    (opportunities m e = 2 ↔ m = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 23).take 4 = ["מנין", "לזקן", "שלא", "יטריח"] ∧
     (words.drop 49).take 6 = ["ואפ\"ה", "כמה", "דאפשר", "ליה", "לא", "ניטרח"]) ∧
    (avoidableBurden true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MorningAndEveningWithoutBurden
