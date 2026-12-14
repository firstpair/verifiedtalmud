import VerifiedTalmud.Catalog
/-! 5a:8–9. The flags record that the owner has died and that the offering is a guilt offering. The flags record a sin offering and slaughter for its sake. “It” limits the disqualification to the sin offering. -/
namespace Talmud.GuiltOfferingNotForItsSake
open Catalog

def paragraph8 : List String := ["יתיב", "רבי", "זירא", "ורבי", "יצחק", "בר", "אבא", "ויתיב", "אביי", "גבייהו", "ויתבי", "וקאמרי", "קשיא", "ליה", "לריש", "לקיש", "אשם", "דלא", "אתי", "לאחר", "מיתה", "ונסיב", "לה", "תלמודא", "מוצא", "שפתיך", "אימא", "הבא", "בנדר", "ובנדבה", "לייתי", "ולא", "לירצי", "אשם", "לא", "לייתי", "כלל"]
def paragraph9 : List String := ["אמר", "להו", "אביי", "ריש", "לקיש", "מהכא", "פתח", "(ויקרא", "ד,", "לג)", "ושחט", "אותה", "לחטאת", "אותה", "לשמה", "כשרה", "שלא", "לשמה", "פסולה", "הא", "שאר", "קדשים", "שלא", "לשמן", "כשירין", "יכול", "ירצו", "ת\"ל", "מוצא", "שפתיך"]

def words : List String := paragraph8 ++ paragraph9
abbrev brought (afterDeath guiltOffering : Bool) := !(afterDeath && guiltOffering)
abbrev fit (sinOffering forItsSake : Bool) := !sinOffering || forItsSake

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["יתיב", "רבי", "זירא"]) else
  if p = «abaye» then decide ((words.drop 7).take 3 = ["ויתיב", "אביי", "גבייהו"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 39).take 4 = ["אביי", "ריש", "לקיש", "מהכא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 16).take 5 = ["אשם", "דלא", "אתי", "לאחר", "מיתה"]) ∧
    (brought true g = false ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (s k : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 50).take 6 = ["אותה", "לשמה", "כשרה", "שלא", "לשמה", "פסולה"]) ∧
    (fit s k = false ↔ s = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases k <;> decide

end Talmud.GuiltOfferingNotForItsSake
