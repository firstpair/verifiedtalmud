import VerifiedTalmud.Catalog
/-! 22a:13–16. A true flag marks people entering during the reading and a false flag people leaving. The flag marks the middle of the three readers. -/
namespace Talmud.MiddleReaderRepeats
open Catalog

def paragraph13 : List String := ["פשיטא", "השתא", "ומה", "אתחלתא", "דקא", "מקיל", "תנא", "קמא", "מחמירי", "יש", "אומרים", "שיור", "דמחמיר", "ת\"ק", "לא", "כ\"ש", "דמחמירי", "יש", "אומרים"]
def paragraph14 : List String := ["מהו", "דתימא", "נכנסין", "שכיחי", "יוצאין", "לא", "שכיחי", "דמנחי", "ספר", "תורה", "ונפקי", "קמ\"ל"]
def paragraph15 : List String := ["ות\"ק", "מ\"ש", "שיורי", "דלא", "משום", "יוצאין", "אתחולי", "נמי", "גזירה", "משום", "הנכנסין", "אמרי", "מאן", "דעייל", "שיולי", "שייל"]
def paragraph16 : List String := ["שלח", "ליה", "רבה", "בריה", "דרבא", "לרב", "יוסף", "הלכתא", "מאי", "שלח", "ליה", "הלכתא", "דולג", "ואמצעי", "דולגן:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev frequent (entering : Bool) := entering
abbrev repeats (middle : Bool) := middle

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 52).take 2 = ["לרב", "יוסף"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 21).take 5 = ["נכנסין", "שכיחי", "יוצאין", "לא", "שכיחי"]) ∧
    (frequent e = false ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 58).take 4 = ["הלכתא", "דולג", "ואמצעי", "דולגן:"]) ∧
    (repeats m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MiddleReaderRepeats
