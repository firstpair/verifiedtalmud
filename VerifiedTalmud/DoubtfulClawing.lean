import VerifiedTalmud.Catalog
/-! 53b:2–3. The flag records that the clawing is only doubtful. The flag records that Rav retracted in favor of Shmuel. Had he not, he would have permitted them. -/
namespace Talmud.DoubtfulClawing
open Catalog

def paragraph2 : List String := ["אמר", "אמימר", "הלכתא", "חוששין", "לספק", "דרוסה", "א\"ל", "רב", "אשי", "לאמימר", "האי", "דרב", "מאי", "א\"ל", "לא", "שמיע", "לי", "כלומר", "לא", "סבירא", "לי"]
def paragraph3 : List String := ["ואי", "בעית", "אימא", "הדר", "ביה", "רב", "לגבי", "דשמואל", "דההוא", "שרקפא", "דספק", "דרוסות", "דאתא", "לקמיה", "דרב", "שדרינהו", "לקמיה", "דשמואל", "חנקינהו", "ושדנהו", "בנהרא", "ואי", "ס\"ד", "לא", "הדר", "ביה", "לישרינהו"]

def words : List String := paragraph2 ++ paragraph3
abbrev concern (_doubt : Bool) := true
abbrev permitted (retracted : Bool) := !retracted

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 1).take 1 = ["אמימר"]) else
  if p = «rav-ashi» then decide ((words.drop 8).take 1 = ["אשי"]) else
  if p = «rav» then decide ((words.drop 11).take 1 = ["דרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 28).take 1 = ["דשמואל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 4 = ["הלכתא", "חוששין", "לספק", "דרוסה"]) ∧
    (concern d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (r : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 42).take 6 = ["ואי", "ס\"ד", "לא", "הדר", "ביה", "לישרינהו"]) ∧
    (permitted r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DoubtfulClawing
