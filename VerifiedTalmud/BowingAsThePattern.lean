import VerifiedTalmud.Catalog
/-! 60b:18–20. The second flag marks an act of honor that is not one of the inner services. Rava bar Rav Ḥanan is identified with the catalog’s Rabba bar Rav Ḥanan, Abaye’s colleague. The suggested answer keeps the verse of sacrifice for intention carried from one service to another, which the dispute cited from Rabbi Yoḥanan concerns. An inner service is liable either way. -/
namespace Talmud.BowingAsThePattern
open Catalog

def paragraph18 : List String := ["אמר", "ליה", "רבא", "בר", "רב", "חנן", "לאביי", "אימא", "יצאה", "השתחואה", "ללמד", "על", "הכלל", "כולו"]
def paragraph19 : List String := ["וכי", "תימא", "זובח", "למה", "לי", "לגופיה", "דמחשבין", "מעבודה", "לעבודה"]
def paragraph20 : List String := ["דאיתמר", "השוחט", "בהמה", "לזרוק", "דמה", "לעבודת", "כוכבים", "ולהקטיר", "חלבה", "לעבודת", "כוכבים", "רבי", "יוחנן", "אמר"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev liableToDeath (innerService honorOnly bowingTeaches : Bool) := innerService || (honorOnly && bowingTeaches)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-chanan» then decide ((words.drop 2).take 4 = ["רבא", "בר", "רב", "חנן"]) else
  if p = «abaye» then decide ((words.drop 6).take 1 = ["לאביי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 34).take 3 = ["רבי", "יוחנן", "אמר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbah-b-rav-chanan» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 7 = ["אימא", "יצאה", "השתחואה", "ללמד", "על", "הכלל", "כולו"]) ∧
    (liableToDeath false true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (h b : Bool) :
    (inPassage «rabbah-b-rav-chanan» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 3 = ["דמחשבין", "מעבודה", "לעבודה"]) ∧
    (liableToDeath true h b = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

end Talmud.BowingAsThePattern
