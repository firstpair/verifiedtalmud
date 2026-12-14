import VerifiedTalmud.Catalog
/-! 56a:3–4. A true flag means the matter wells up under the hand. The answer relies on the softness of the lower membrane. -/
namespace Talmud.BubblingTestForThePuncture
open Catalog

def paragraph3 : List String := ["גמ׳", "רב", "ושמואל", "ולוי", "דאמרי", "מכניס", "ידו", "לפנים", "ובודק", "אם", "מבצבץ", "ועולה", "טרפה", "ואם", "לאו", "כשרה"]
def paragraph4 : List String := ["הניחא", "למאן", "דאמר", "עד", "דמנקיב", "קרמא", "תתאה", "אלא", "למאן", "דאמר", "אינקיב", "עילאה", "אע\"ג", "דלא", "אינקב", "תתאה", "ניחוש", "דלמא", "עילאה", "אינקיב", "תתאה", "לא", "אינקיב", "אי", "איתא", "דאינקיב", "עילאה", "תתאה", "אגב", "רוככיה", "מיפקע", "פקע"]

def words : List String := paragraph3 ++ paragraph4
abbrev tereifa (bubbles : Bool) := bubbles
abbrev lowerBursts (upperPierced : Bool) := upperPierced

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["ושמואל"]) else
  if p = «levi-b-sisi» then decide ((words.drop 3).take 1 = ["ולוי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 9).take 7 = ["אם", "מבצבץ", "ועולה", "טרפה", "ואם", "לאו", "כשרה"]) ∧
    (tereifa b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 44).take 4 = ["אגב", "רוככיה", "מיפקע", "פקע"]) ∧
    (lowerBursts u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.BubblingTestForThePuncture
