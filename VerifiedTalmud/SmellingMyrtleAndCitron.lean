import VerifiedTalmud.Catalog
/-! 37b:4–6. The first flag separates a myrtle from a citron. The second separates a plant still attached on Shabbat from one set aside for the commandment. The right hand holds the three bound species and the left the citron, as Rabba rules. -/
namespace Talmud.SmellingMyrtleAndCitron
open Catalog

def paragraph4 : List String := ["ואמר", "רבה", "הדס", "של", "מצוה", "אסור", "להריח", "בו", "אתרוג", "של", "מצוה", "מותר", "להריח", "בו", "מ\"ט", "הדס", "דלריחא", "קאי", "כי", "אקצייה", "מריחא", "אקצייה", "אתרוג", "דלאכילה", "קאי", "כי", "אקצייה", "מאכילה", "אקצייה"]
def paragraph5 : List String := ["ואמר", "רבה", "הדס", "במחובר", "מותר", "להריח", "בו", "אתרוג", "במחובר", "אסור", "להריח", "בו", "מ\"ט", "הדס", "דלהריח", "קאי", "אי", "שרית", "ליה", "לא", "אתי", "למגזייה", "אתרוג", "דלאכילה", "קאי", "אי", "שרית", "ליה", "אתי", "למגזייה"]
def paragraph6 : List String := ["ואמר", "רבה", "לולב", "בימין", "ואתרוג", "בשמאל", "מ\"ט", "הני", "תלתא", "מצות", "והאי", "חדא", "מצוה", "א\"ל", "ר'", "ירמיה", "לר'", "זריקא", "מאי", "טעם", "לא", "מברכינן", "אלא", "על", "נטילת", "לולב", "הואיל", "וגבוה", "מכולן", "ולגבהיה", "לאתרוג", "ולבריך", "א\"ל", "הואיל", "ובמינו", "גבוה", "מכולן:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev maySmell (myrtle attached : Bool) := myrtle == attached

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["ואמר", "רבה"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 74).take 1 = ["ירמיה"]) else
  if p = «rabbi-zerika» then decide ((words.drop 76).take 1 = ["זריקא"]) else
  false

theorem textualCase (m a : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-zerika» = true ∧
     (words.drop 2).take 12 = ["הדס", "של", "מצוה", "אסור", "להריח", "בו", "אתרוג", "של", "מצוה", "מותר", "להריח", "בו"] ∧
     (words.drop 31).take 10 = ["הדס", "במחובר", "מותר", "להריח", "בו", "אתרוג", "במחובר", "אסור", "להריח", "בו"]) ∧
    (maySmell m a = true ↔ m = a) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> decide

theorem consequence (r l : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-zerika» = true ∧
     (words.drop 66).take 6 = ["הני", "תלתא", "מצות", "והאי", "חדא", "מצוה"]) ∧
    (r = 3 → l = 1 → l < r ∧ r + l = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SmellingMyrtleAndCitron
