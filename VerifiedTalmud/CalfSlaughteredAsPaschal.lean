import VerifiedTalmud.Catalog
/-! 72b:6. The flags mark that he was preoccupied with the offering and that the animal was blemished. The Rav Beivai who reports the ruling is not linked. He is preoccupied with the calf but not with blemished animals, about which Rabbi Yoḥanan reports that Rabbi Meir conceded. -/
namespace Talmud.CalfSlaughteredAsPaschal
open Catalog

def words : List String := ["אמר", "רב", "ביבי", "אמר", "רבי", "אלעזר", "פוטר", "היה", "רבי", "מאיר", "אפי'", "עגל", "של", "זבחי", "שלמים", "ששחטו", "לשום", "הפסח", "א\"ל", "רבי", "זירא", "לרב", "ביבי", "והאמר", "רבי", "יוחנן", "מודה", "היה", "רבי", "מאיר", "בבעלי", "מומין", "א\"ל", "בבעלי", "מומין", "לא", "טריד", "בהו", "והאי", "טריד", "ביה"]

abbrev exempt (preoccupied blemished : Bool) := preoccupied && !blemished

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 4).take 3 = ["רבי", "אלעזר", "פוטר"]) else
  if p = «rabbi-meir» then decide ((words.drop 6).take 4 = ["פוטר", "היה", "רבי", "מאיר"]) else
  if p = «rav-zera» then decide ((words.drop 19).take 4 = ["רבי", "זירא", "לרב", "ביבי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 3 = ["והאמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (p b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 7 = ["עגל", "של", "זבחי", "שלמים", "ששחטו", "לשום", "הפסח"]) ∧
    (exempt p b = true ↔ (p = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 8 = ["בבעלי", "מומין", "לא", "טריד", "בהו", "והאי", "טריד", "ביה"]) ∧
    (exempt true false = true ∧ exempt false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CalfSlaughteredAsPaschal
