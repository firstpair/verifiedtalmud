import VerifiedTalmud.Catalog
/-! 20b:2–4. The first flag marks a new moon born before midday, the second clear skies. Shmuel claimed he could arrange the calendar for the whole Diaspora; he did not know the baraita on a moon born before or after midday, which decides whether it is seen that day. The first flag marks a night belonging to the new month, the second a day. Rabbi Zeira sent that both a night and a day must belong to the month. -/
namespace Talmud.ShmuelAndTheBirthOfTheMoon
open Catalog

def paragraph2 : List String := ["אמר", "שמואל", "יכילנא", "לתקוני", "לכולה", "גולה"]
def paragraph3 : List String := ["אמר", "ליה", "אבא", "אבוה", "דרבי", "שמלאי", "לשמואל", "ידע", "מר", "האי", "מילתא", "דתניא", "בסוד", "העיבור", "נולד", "קודם", "חצות", "או", "נולד", "אחר", "חצות", "א\"ל", "לא", "אמר", "ליה", "מדהא", "לא", "ידע", "מר", "איכא", "מילי", "אחרנייתא", "דלא", "ידע", "מר"]
def paragraph4 : List String := ["כי", "סליק", "רבי", "זירא", "שלח", "להו", "צריך", "שיהא", "לילה", "ויום", "מן", "החדש"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev visibleSameDay (bornBeforeNoon clearSky : Bool) : Bool := bornBeforeNoon && clearSky
abbrev countsForMonth (night day : Bool) : Bool := night && day

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שמואל"]) else
  if p = «rav-zera» then decide ((words.drop 43).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 20).take 7 = ["נולד", "קודם", "חצות", "או", "נולד", "אחר", "חצות"]) ∧
    (visibleSameDay true c = c ∧ visibleSameDay false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 47).take 6 = ["צריך", "שיהא", "לילה", "ויום", "מן", "החדש"]) ∧
    (countsForMonth true d = d ∧ countsForMonth false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ShmuelAndTheBirthOfTheMoon
