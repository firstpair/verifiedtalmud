import VerifiedTalmud.Catalog
/-! 10b:16–19. Measure in thirds of a finger. Each side equals the gap, so standing exceeds the breach only from two sides. Each side is smaller than the gap, but both together exceed it. -/
namespace Talmud.OneSideOrTwo
open Catalog

def paragraph16 : List String := ["א\"ל", "לאיי", "פליגיתו", "ובעומד", "מרובה", "על", "הפרוץ", "משתי", "רוחות", "פליגיתו", "לדידך", "הוי", "עומד", "משתי", "רוחות", "לרבין", "מרוח", "אחת", "הוי", "עומד", "משתי", "רוחות", "לא", "הוי", "עומד"]
def paragraph17 : List String := ["דאי", "סלקא", "דעתך", "לא", "פליגיתו", "לרבין", "הכי", "איבעי", "ליה", "למימר", "אצבע", "ושליש", "מכאן", "ואצבע", "ושליש", "מכאן", "ואצבע", "ושליש", "ריוח", "באמצע"]
def paragraph18 : List String := ["ואלא", "מאי", "פליגינן", "לדידי", "הכי", "איבעי", "לי", "למימר", "אצבע", "ושני", "שלישים", "מכאן", "ואצבע", "ושני", "שלישים", "מכאן", "ואצבעיים", "ושני", "שלישים", "ריוח", "באמצע"]
def paragraph19 : List String := ["אלא", "אי", "איכא", "למימר", "דפלגינן", "בפרוץ", "כעומד", "פלגינן:"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev standsTwo2222 (a b gap : Nat) : Bool := decide (gap < a + b)
abbrev standsOne2222 (a gap : Nat) : Bool := decide (gap < a)

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 15).take 1 = ["לרבין"]) else
  false

theorem textualCase  :
    (inPassage «ravin» = true ∧
     (words.drop 35).take 10 = ["אצבע", "ושליש", "מכאן", "ואצבע", "ושליש", "מכאן", "ואצבע", "ושליש", "ריוח", "באמצע"]) ∧
    (standsTwo2222 4 4 4 = true ∧ standsOne2222 4 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravin» = true ∧
     (words.drop 53).take 13 = ["אצבע", "ושני", "שלישים", "מכאן", "ואצבע", "ושני", "שלישים", "מכאן", "ואצבעיים", "ושני", "שלישים", "ריוח", "באמצע"]) ∧
    (standsTwo2222 5 5 8 = true ∧ standsOne2222 5 8 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneSideOrTwo
