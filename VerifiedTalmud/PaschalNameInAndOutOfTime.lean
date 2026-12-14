import VerifiedTalmud.Catalog
/-! 62b:4–7. The record stores only the ruling spelled out in full. Rabbi Eliezer, who disqualifies, appears as an abbreviation. The first flag marks the time of the Paschal offering and the second a slaughter under the other name. At its time the mismatch disqualifies in both directions; outside its time it does not. -/
namespace Talmud.PaschalNameInAndOutOfTime
open Catalog

def paragraph4 : List String := ["מתיב", "רב", "הונא", "בריה", "דרב", "יהושע", "הפסח", "שעברה", "שנתו", "ושחטו", "בזמנו", "לשמו", "וכן", "השוחט", "אחרים", "לשם", "פסח", "בזמנו", "ר\"א", "פוסל", "ורבי", "יהושע", "מכשיר"]
def paragraph5 : List String := ["טעמא", "בזמנו", "הא", "שלא", "בזמנו", "כשר", "ואמאי", "נימא", "הואיל", "ובזמנו", "פוסל", "שלא", "בזמנו", "נמי", "פוסל"]
def paragraph6 : List String := ["אמר", "רב", "פפא", "שאני", "התם", "דאמר", "קרא", "(שמות", "יב,", "כז)", "ואמרתם", "זבח", "פסח", "הוא", "הוא", "בהוייתו", "לא", "הוא", "לשום", "אחרים", "ולא", "אחרים", "לשמו"]
def paragraph7 : List String := ["בזמנו", "שהוא", "פסול", "לשום", "אחרים", "אחרים", "פסולין", "לשמו", "שלא", "בזמנו", "שהוא", "כשר", "לשום", "אחרים", "אחרים", "כשרים", "לשמו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev validFor (p : Person) : Option Bool := if p = «rabbi-yehoshua-b-hananyah» then some true else none
abbrev fit (inTime otherName : Bool) := !(inTime && otherName)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 0).take 6 = ["מתיב", "רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 20).take 3 = ["ורבי", "יהושע", "מכשיר"]) else
  if p = «rav-pappa» then decide ((words.drop 38).take 4 = ["אמר", "רב", "פפא", "שאני"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 20).take 3 = ["ורבי", "יהושע", "מכשיר"]) ∧
    (validFor «rabbi-yehoshua-b-hananyah» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 61).take 17 = ["בזמנו", "שהוא", "פסול", "לשום", "אחרים", "אחרים", "פסולין", "לשמו", "שלא", "בזמנו", "שהוא", "כשר", "לשום", "אחרים", "אחרים", "כשרים", "לשמו"]) ∧
    (fit true true = false ∧ fit false n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.PaschalNameInAndOutOfTime
