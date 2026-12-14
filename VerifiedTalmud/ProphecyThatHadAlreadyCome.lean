import VerifiedTalmud.Catalog
/-! 25a:12–14. The first flag marks one who had already received prophecy in the Land, the second that he is in Babylonia; Babylonia prevents a first revelation. The objector is given in two versions (Rav Naḥman or Rav Ḥanan bar Ḥisda), so neither is named. The doubled “haya” teaches that the word had already come to him before he went into exile. -/
namespace Talmud.ProphecyThatHadAlreadyCome
open Catalog

def paragraph12 : List String := ["פתח", "עליה", "רבי", "אבא", "ראוי", "היה", "רבינו", "שתשרה", "עליו", "שכינה", "אלא", "שבבל", "גרמה", "ליה"]
def paragraph13 : List String := ["מתיב", "רב", "נחמן", "בר", "חסדא", "ואמרי", "לה", "רב", "חנן", "בר", "חסדא", "(יחזקאל", "א,", "ג)", "היה", "היה", "דבר", "ה'", "אל", "יחזקאל", "בן", "בוזי", "הכהן", "בארץ", "כשדים"]
def paragraph14 : List String := ["טפח", "ליה", "אבוה", "בסנדליה", "א\"ל", "לאו", "אמינא", "לך", "לא", "תיטרוד", "עלמא", "מאי", "היה", "שהיה", "כבר"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev prophecyAbroad (hadItBefore inBabylonia : Bool) : Bool := !inBabylonia || hadItBefore

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 2).take 2 = ["רבי", "אבא"]) else
  if p = «ezekiel» then decide ((words.drop 33).take 1 = ["יחזקאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 4).take 10 = ["ראוי", "היה", "רבינו", "שתשרה", "עליו", "שכינה", "אלא", "שבבל", "גרמה", "ליה"]) ∧
    (prophecyAbroad false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 50).take 4 = ["מאי", "היה", "שהיה", "כבר"]) ∧
    (prophecyAbroad true true = true ∧ prophecyAbroad false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProphecyThatHadAlreadyCome
