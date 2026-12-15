import VerifiedTalmud.Catalog
/-! 3a:9–10. The first flag marks that a spirit entered him, the second that the woman is his wife. Without the spirit he does not warn her. Rabbi Yishmael is the Tanna Rabbi Yishmael ben Elisha. The first flag marks a following verse that fixes the time, the second the form “ve’avar”. There, “and you return afterward” shows the passing over is still to come. -/
namespace Talmud.SpiritThatEnteredTheHusband
open Catalog

def paragraph9 : List String := ["התם", "מדכתיב", "(במדבר", "לב,", "כב)", "ונכבשה", "הארץ", "לפני", "ה'", "ואחר", "תשובו", "משמע", "דלהבא", "אלא", "הכא", "אי", "ס\"ד", "כדכתיבי", "ועבר", "בתר", "טומאה", "וסתירה", "קינוי", "למה", "לי"]
def paragraph10 : List String := ["תנא", "דבי", "רבי", "ישמעאל", "אין", "אדם", "מקנא", "לאשתו", "אא\"כ", "נכנסה", "בו", "רוח", "שנאמר", "ועבר", "עליו", "רוח", "קנאה", "וקנא", "את", "אשתו", "מאי", "רוח"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayWarn (spiritEntered : Bool) (wife : Bool) : Bool := spiritEntered && wife
abbrev pastTense (laterVerse vavForm : Bool) : Bool := vavForm && !laterVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 27).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 29).take 8 = ["אין", "אדם", "מקנא", "לאשתו", "אא\"כ", "נכנסה", "בו", "רוח"]) ∧
    (mayWarn false w = false ∧ mayWarn true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 5).take 6 = ["ונכבשה", "הארץ", "לפני", "ה'", "ואחר", "תשובו"]) ∧
    (pastTense true v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SpiritThatEnteredTheHusband
