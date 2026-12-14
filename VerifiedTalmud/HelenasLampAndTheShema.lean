import VerifiedTalmud.Catalog
/-! 37b:2–3. The first flag marks sunrise; the second marks sparks reflected from the lamp. The first flag marks the men of the priestly watch, who rise too early; the second marks the rest of the people of Jerusalem. -/
namespace Talmud.HelenasLampAndTheShema
open Catalog

def paragraph2 : List String := ["הילני", "אמו", "עשתה", "נברשת", "של", "זהב", "וכו'", "תנא", "בשעה", "שהחמה", "זורחת", "ניצוצות", "יוצאין", "ממנה", "והכל", "יודעין", "שהגיע", "זמן", "קריאת", "שמע"]
def paragraph3 : List String := ["מיתיבי", "הקורא", "את", "שמע.", "שחרית", "עם", "אנשי", "משמר", "ואנשי", "מעמד", "לא", "יצא", "מפני", "שאנשי", "משמר", "משכימין", "ואנשי", "מעמד", "מאחרים", "אמר", "אביי", "לשאר", "עמא", "דבירושלים"]

def words : List String := paragraph2 ++ paragraph3
abbrev shemaSignal (sunrise sparks : Bool) : Bool := sunrise && sparks
abbrev signalFor (priestlyWatch restOfCity : Bool) : Bool := !priestlyWatch && restOfCity

def inPassage (p : Person) : Bool :=
  if p = «queen-helena» then decide ((words.drop 0).take 1 = ["הילני"]) else
  if p = «abaye» then decide ((words.drop 40).take 1 = ["אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «queen-helena» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 11).take 3 = ["ניצוצות", "יוצאין", "ממנה"]) ∧
    (shemaSignal true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «queen-helena» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 41).take 3 = ["לשאר", "עמא", "דבירושלים"]) ∧
    (signalFor false r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HelenasLampAndTheShema
