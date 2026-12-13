import VerifiedTalmud.Catalog
/-! 11b:2. After the threads were hung uncut, Rav and Shmuel give different outcomes exactly when the ends are subsequently cut. While the loops remain uncut both readings predict invalidity. The report of that initial case by itself cannot establish permanent invalidity. -/
namespace Talmud.CuttingTheSuspendedThreads
open Catalog

def words : List String := ["מיתיבי", "תלאן", "ולא", "פסק", "ראשי", "חוטין", "שלהן", "פסולין", "מאי", "לאו", "פסולין", "לעולם", "ותיובתא", "דרב", "אמר", "לך", "רב", "מאי", "פסולין", "פסולין", "עד", "שיפסקו", "ושמואל", "אמר", "פסולין", "לעולם", "וכן", "אמר", "לוי", "פסולין", "לעולם", "וכן", "אמר", "רב", "מתנה", "אמר", "שמואל", "פסולין", "לעולם"]

def repairable (cut : Bool) := cut
def permanent (_cut : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 16).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 1 = ["ושמואל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 12 = ["אמר", "לך", "רב", "מאי", "פסולין", "פסולין", "עד", "שיפסקו", "ושמואל", "אמר", "פסולין", "לעולם"]) ∧
    (repairable c ≠ permanent c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 7 = ["תלאן", "ולא", "פסק", "ראשי", "חוטין", "שלהן", "פסולין"] ∧
     (words.drop 19).take 3 = ["פסולין", "עד", "שיפסקו"]) ∧
    ((repairable c = false ∧ permanent c = false) ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CuttingTheSuspendedThreads
