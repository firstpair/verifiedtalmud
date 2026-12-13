import VerifiedTalmud.Catalog
/-! 21a:1–2. Immediately after the introductory imperative the first account has one demonstrative form and the second another. Their next two words agree. Removing the introductory words through the differing demonstrative leaves identical strings of eight words in the two accounts. -/
namespace Talmud.RavaAndTheTwoIntroductionsToTheCorrection
open Catalog

def paragraph1 : List String := ["מכל", "מקום", "קשיא", "אמר", "רבא", "אימא", "וכן", "הוא", "עושה", "חותך", "שדרה", "ומפרקת", "בלא", "רוב", "בשר"]
def paragraph2 : List String := ["כי", "סליק", "רבי", "זירא", "אשכחיה", "לר'", "אמי", "דיתיב", "וקאמר", "לה", "להא", "שמעתא", "אמר", "ליה", "וכי", "מתה", "עומד", "ומולק", "(דניאל", "ד,", "טז)", "אשתומם", "כשעה", "חדא", "אמר", "ליה", "אימא", "כך", "הוא", "עושה", "חותך", "שדרה", "ומפרקת", "בלא", "רוב", "בשר"]

def words : List String := paragraph1 ++ paragraph2
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def firstQuote := paragraph1.map letters
def secondQuote := paragraph2.map letters

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["רבא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 21).take 1 = ["אמי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 3).take 6 = ["אמר", "רבא", "אימא", "וכן", "הוא", "עושה"] ∧
     (words.drop 39).take 6 = ["אמר", "ליה", "אימא", "כך", "הוא", "עושה"]) ∧
    (let a := firstQuote.drop 6; let b := secondQuote.drop (41 + 1 - paragraph1.length); a.head? ≠ b.head? ∧ a.tail.take 2 = b.tail.take 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 5).take 4 = ["אימא", "וכן", "הוא", "עושה"] ∧
     (words.drop 36).take 3 = ["אשתומם", "כשעה", "חדא"] ∧
     (words.drop 41).take 4 = ["אימא", "כך", "הוא", "עושה"]) ∧
    (let b := secondQuote.drop (41 + 2 - paragraph1.length); firstQuote.drop 7 = b ∧ b.length = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaAndTheTwoIntroductionsToTheCorrection
