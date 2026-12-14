import VerifiedTalmud.Catalog
/-! 75a:4–5. The first flag marks the righteous and the second Torah scholars, the ḥaverim of the verse. Rabba cites Rabbi Yoḥanan: the feast is made for them. The first flag marks the remainder of the leviathan and the second merchants, the kena’anim of the verse. The remainder is divided and sold in the markets of Jerusalem. -/
namespace Talmud.LeviathanFeastAndMarket
open Catalog

def paragraph4 : List String := ["אמר", "רבה", "א\"ר", "יוחנן", "עתיד", "הקב\"ה", "לעשות", "סעודה", "לצדיקים", "מבשרו", "של", "לויתן", "שנאמר", "(איוב", "מ,", "ל)", "יכרו", "עליו", "חברים", "ואין", "כרה", "אלא", "סעודה", "שנאמר", "(מלכים", "ב", "ו,", "כג)", "ויכרה", "להם", "כרה", "גדולה", "ויאכלו", "וישתו", "ואין", "חברים", "אלא", "תלמידי", "חכמים", "שנאמר", "(שיר", "השירים", "ח,", "יג)", "היושבת", "בגנים", "חברים", "מקשיבים", "לקולך", "השמיעני"]
def paragraph5 : List String := ["והשאר", "מחלקין", "אותו", "ועושין", "בו", "סחורה", "בשוקי", "ירושלים", "שנאמר", "(איוב", "מ,", "ל)", "יחצוהו", "בין", "כנענים", "ואין", "כנענים", "אלא", "תגרים", "שנאמר", "(הושע", "יב,", "ח)", "כנען", "בידו", "מאזני", "מרמה", "לעשק", "אהב", "ואי", "בעית", "אימא", "מהכא", "(ישעיהו", "כג,", "ח)", "אשר", "סוחריה", "שרים", "כנעניה", "נכבדי", "ארץ"]

def words : List String := paragraph4 ++ paragraph5
abbrev atTheFeast (righteous scholar : Bool) := righteous && scholar
abbrev soldInMarket (remainder merchants : Bool) := remainder && merchants

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 5 = ["ואין", "חברים", "אלא", "תלמידי", "חכמים"]) ∧
    (atTheFeast r s = true ↔ r = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 65).take 4 = ["ואין", "כנענים", "אלא", "תגרים"]) ∧
    (soldInMarket true m = m ∧ soldInMarket false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.LeviathanFeastAndMarket
