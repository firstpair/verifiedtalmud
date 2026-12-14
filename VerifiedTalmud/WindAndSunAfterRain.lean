import VerifiedTalmud.Catalog
/-! 3b:10–11. The first flag records that the wind follows rain, the second that it comes gently and raises no dust; a forceful wind spoils the rain. Wind and cloud after rain are each worth one rain; sunshine after rain is worth two rains. -/
namespace Talmud.WindAndSunAfterRain
open Catalog

def paragraph10 : List String := ["לא", "קשיא", "הא", "דאתא", "ניחא", "הא", "דאתא", "רזיא", "(ואי", "בעית", "אימא)", "הא", "דמעלה", "אבק", "הא", "דלא", "מעלה", "אבק"]
def paragraph11 : List String := ["ואמר", "רב", "יהודה", "זיקא", "דבתר", "מיטרא", "כמיטרא", "עיבא", "דבתר", "מיטרא", "כמיטרא", "שימשא", "דבתר", "מיטרא", "כתרי", "מטרי", "למעוטי", "מאי", "למעוטי", "גילהי", "דליליא", "ושמשא", "דביני", "קרחי"]

def words : List String := paragraph10 ++ paragraph11
abbrev windHelps (afterRain gentle : Bool) := afterRain && gentle
abbrev rainsWorth (sun : Bool) : Nat := if sun then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 18).take 4 = ["ואמר", "רב", "יהודה", "זיקא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 2).take 6 = ["הא", "דאתא", "ניחא", "הא", "דאתא", "רזיא"]) ∧
    (windHelps true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 29).take 5 = ["שימשא", "דבתר", "מיטרא", "כתרי", "מטרי"]) ∧
    (rainsWorth true = 2 * rainsWorth false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WindAndSunAfterRain
