import VerifiedTalmud.Catalog
/-! 54a:13–14. The flag marks a pierced brain membrane. The first flag marks a flayed animal and the second one who follows Rabbi Meir; the Sages disqualify it. -/
namespace Talmud.SkullAndFlayedAnimal
open Catalog

def paragraph13 : List String := ["מתני׳", "ואלו", "כשרות", "בבהמה", "ניקבה", "הגרגרת", "או", "שנסדקה", "עד", "כמה", "תחסר", "רשב\"ג", "אומר", "עד", "כאיסר", "האיטלקי", "נפחתה", "הגולגולת", "ולא", "ניקב", "קרום", "של", "מוח", "ניקב", "הלב", "ולא", "לבית", "חללו", "נשברה", "השדרה", "ולא", "נפסק", "החוט", "שלה", "ניטלה", "הכבד", "ונשתייר", "הימנה", "כזית"]
def paragraph14 : List String := ["המסס", "ובית", "הכוסות", "שניקבו", "זה", "לתוך", "זה", "ניטל", "הטחול", "ניטלו", "הכליות", "ניטל", "לחי", "התחתון", "ניטלה", "האם", "שלה", "וחרותה", "בידי", "שמים", "הגלודה", "רבי", "מאיר", "מכשיר", "וחכמים", "פוסלין:"]

def words : List String := paragraph13 ++ paragraph14
abbrev skullFit (membranePierced : Bool) := !membranePierced
abbrev flayedFit (flayed followsMeir : Bool) := !flayed || followsMeir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 60).take 3 = ["רבי", "מאיר", "מכשיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 7 = ["נפחתה", "הגולגולת", "ולא", "ניקב", "קרום", "של", "מוח"]) ∧
    (skullFit m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (f m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 59).take 5 = ["הגלודה", "רבי", "מאיר", "מכשיר", "וחכמים"]) ∧
    (flayedFit f m = false ↔ f = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.SkullAndFlayedAnimal
