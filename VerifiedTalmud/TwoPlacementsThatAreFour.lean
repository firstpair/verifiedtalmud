import VerifiedTalmud.Catalog
/-! 53b:4–5. Rav places the blood on two opposite corners, each placement reaching two sides; Shmuel makes one placement shaped like a gamma. The first flag marks encircling the altar like a thread, the second a single throw. Neither is valid; the placements are two that reach four sides. -/
namespace Talmud.TwoPlacementsThatAreFour
open Catalog

def paragraph4 : List String := ["ודמה", "טעון", "שתי", "מתנות:", "היכי", "עביד", "אמר", "רב", "נותן", "וחוזר", "ונותן", "ושמואל", "אמר", "מתנה", "אחת", "כמין", "גמא", "נותן"]
def paragraph5 : List String := ["כתנאי", "יכול", "יזרקנו", "זריקה", "אחת", "ת\"ל", "סביב", "אי", "סביב", "יכול", "יקיפנו", "כחוט", "ת\"ל", "וזרקו", "הא", "כיצד", "כמין", "גמא", "(ודמה", "טעון)", "שתי", "מתנות", "שהן", "ארבע"]

def words : List String := paragraph4 ++ paragraph5
abbrev sidesReached (placements perPlacement : Nat) : Nat := placements * perPlacement
abbrev validSprinkling (encircles oneThrow : Bool) : Bool := !encircles && !oneThrow

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 3 = ["אמר", "רב", "נותן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 3 = ["נותן", "וחוזר", "ונותן"]) ∧
    (sidesReached 2 2 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 3 = ["יכול", "יקיפנו", "כחוט"]) ∧
    (validSprinkling e false = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TwoPlacementsThatAreFour
