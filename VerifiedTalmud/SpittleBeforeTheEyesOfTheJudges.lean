import VerifiedTalmud.Catalog
/-! 101b:1–2. The flags mark that the judges see and that the spittle comes from the yevama’s mouth. Rava derives it from “before the eyes of the elders, and she shall spit”. The flags mark that the judge is an Israelite and that he is an expert. From “in Israel” any Israelite qualifies, expert or not. -/
namespace Talmud.SpittleBeforeTheEyesOfTheJudges
open Catalog

def paragraph1 : List String := ["שנאמר", "(שיר", "השירים", "ד,", "ז)", "כולך", "יפה", "רעיתי", "ומום", "אין", "בך", "ואידך", "ההוא", "לעיני", "מאי", "עביד", "ליה", "ההוא", "לכדרבא", "הוא", "דאתא", "דאמר", "רבא", "צריכי", "דייני", "למיחזי", "רוקא", "דקא", "נפיק", "מפומא", "דיבמה", "דכתיב", "לעיני", "הזקנים", "וירקה"]
def paragraph2 : List String := ["ואידך", "נמי", "מיבעי", "ליה", "לכדרבא", "אין", "ה\"נ", "ואלא", "הדיוטו'", "מנא", "ליה", "נפקא", "מבישראל", "ישראל", "כל", "דהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev halitzaSeen (p : Person) (judgesSee spittleFromMouth : Bool) : Bool := decide (p = «rava») && judgesSee && spittleFromMouth
abbrev judgeFit (israelite expert : Bool) : Bool := israelite || (israelite && expert)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 21).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (s m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 23).take 8 = ["צריכי", "דייני", "למיחזי", "רוקא", "דקא", "נפיק", "מפומא", "דיבמה"]) ∧
    (halitzaSeen «rava» s m = true ↔ s = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem consequence (i e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 46).take 5 = ["נפקא", "מבישראל", "ישראל", "כל", "דהו"]) ∧
    (judgeFit i e = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases e <;> decide

end Talmud.SpittleBeforeTheEyesOfTheJudges
