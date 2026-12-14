import VerifiedTalmud.Catalog
/-! 31a:24–26. A true flag marks prayer in the manner the verse reports of Hannah. A true flag marks the place before the prayer, after the blessing that follows Shema, where nothing is added. -/
namespace Talmud.RequestsAfterThePrayer
open Catalog

def paragraph24 : List String := ["יכול", "ישמיע", "קולו", "בתפלתו", "כבר", "מפורש", "על", "ידי", "חנה", "שנאמר", "(שמואל", "א", "א,", "יג)", "וקולה", "לא", "ישמע"]
def paragraph25 : List String := ["יכול", "ישאל", "אדם", "צרכיו", "ואח\"כ", "יתפלל", "כבר", "מפורש", "על", "ידי", "שלמה", "שנאמר", "(מלכים", "א", "ח,", "כח)", "לשמוע", "אל", "הרנה", "ואל", "התפלה", "רנה", "זו", "תפלה", "תפלה", "זו", "בקשה", "אין", "אומר", "דבר", "(בקשה)", "אחר", "אמת", "ויציב", "אבל", "אחר", "התפלה", "אפי'", "כסדר", "וידוי", "של", "יה\"כ", "אומר", "איתמר"]
def paragraph26 : List String := ["נמי", "אמר", "רב", "חייא", "בר", "אשי", "אמר", "רב", "אע\"פ", "שאמרו", "שואל", "אדם", "צרכיו", "בשומע", "תפלה", "אם", "בא", "לומר", "אחר", "תפלתו", "אפילו", "כסדר", "יום", "הכפורים", "אומר:"]

def words : List String := paragraph24 ++ paragraph25 ++ paragraph26
abbrev audible (asHannah : Bool) := !asHannah
abbrev mayRequestAtLength (beforePrayer : Bool) := !beforePrayer

def inPassage (p : Person) : Bool :=
  if p = «hannah» then decide ((words.drop 8).take 1 = ["חנה"]) else
  if p = «king-solomon» then decide ((words.drop 27).take 1 = ["שלמה"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 64).take 3 = ["חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((words.drop 66).take 3 = ["אשי", "אמר", "רב"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «hannah» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 4).take 5 = ["כבר", "מפורש", "על", "ידי", "חנה"]) ∧
    (audible h = false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (b : Bool) :
    (inPassage «hannah» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 76).take 5 = ["אם", "בא", "לומר", "אחר", "תפלתו"]) ∧
    (mayRequestAtLength b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RequestsAfterThePrayer
