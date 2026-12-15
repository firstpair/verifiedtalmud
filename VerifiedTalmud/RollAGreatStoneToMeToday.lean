import VerifiedTalmud.Catalog
/-! 120a:8. The first flag marks slaughter by day, the second that the place demands it. Saul said “roll a great stone to me this day”, so slaughter there had to be by day. The first flag marks a verse requiring slaughter by day, the second a verse telling of slaughter by night. With both, the verses contradict, which the Gemara then resolves. Plain Rabbi Elazar in the Gemara is the Amora Rabbi Elazar ben Pedat. -/
namespace Talmud.RollAGreatStoneToMeToday
open Catalog

def words : List String := ["דרבי", "אלעזר", "רמי", "קראי", "אהדדי", "כתיב", "(שמואל", "א", "יד,", "לג)", "ויאמר", "בגדתם", "גלו", "אלי", "היום", "אבן", "גדולה"]

abbrev slaughterTimeOk (day strict : Bool) : Bool := day || !strict
abbrev conflict (verseDay verseNight : Bool) : Bool := verseDay && verseNight

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 2 = ["דרבי", "אלעזר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 12).take 5 = ["גלו", "אלי", "היום", "אבן", "גדולה"]) ∧
    (slaughterTimeOk d true = d ∧ slaughterTimeOk d false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 2).take 3 = ["רמי", "קראי", "אהדדי"]) ∧
    (conflict true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.RollAGreatStoneToMeToday
