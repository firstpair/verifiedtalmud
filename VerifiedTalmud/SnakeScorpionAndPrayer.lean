import VerifiedTalmud.Catalog
/-! 33a:3–5. Kind 1 is a snake and kind 2 a scorpion; the flag marks a creature pressed upon. The answer is that snakes harm when pressed by the fall. -/
namespace Talmud.SnakeScorpionAndPrayer
open Catalog

def paragraph3 : List String := ["אפי'", "נחש", "כרוך", "על", "עקבו", "לא", "יפסיק:", "אמר", "רב", "ששת", "לא", "שנו", "אלא", "נחש", "אבל", "עקרב", "פוסק"]
def paragraph4 : List String := ["מיתיבי", "נפל", "לגוב", "אריות", "אין", "מעידין", "עליו", "שמת", "נפל", "לחפירה", "מלאה", "נחשים", "ועקרבים", "מעידין", "עליו", "שמת"]
def paragraph5 : List String := ["שאני", "התם", "דאגב", "איצצא", "מזקי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev bites (kind : Nat) (pressed : Bool) := kind == 2 || (kind == 1 && pressed)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 8).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 10).take 7 = ["לא", "שנו", "אלא", "נחש", "אבל", "עקרב", "פוסק"]) ∧
    (bites 1 false = false ∧ bites 2 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 25).take 8 = ["נפל", "לחפירה", "מלאה", "נחשים", "ועקרבים", "מעידין", "עליו", "שמת"] ∧
     (words.drop 35).take 3 = ["דאגב", "איצצא", "מזקי"]) ∧
    (bites 1 p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SnakeScorpionAndPrayer
