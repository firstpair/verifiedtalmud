import VerifiedTalmud.Catalog
/-! 143a:11. Let a be Aaron’s portion and s the combined portion of his sons in one unit. Let s be one son’s share and w the wife’s share. Abaye contrasts this equal division with Aaron’s half. -/
namespace Talmud.AaronHalfShare
open Catalog

def words : List String := ["אמר", "ליה", "אביי", "בשלמא", "התם", "אהרן", "בר", "חלוקה", "הוא", "להכי", "פרט", "ביה", "רחמנא", "למשקל", "פלגא", "אשה", "לאו", "בת", "ירושה", "היא", "דיה", "שתטול", "כאחד", "מן", "הבנים"]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «aaron» then decide ((words.drop 5).take 1 = ["אהרן"]) else
  false

theorem textualCase (a s t : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 3).take 12 = ["בשלמא", "התם", "אהרן", "בר", "חלוקה", "הוא", "להכי", "פרט", "ביה", "רחמנא", "למשקל", "פלגא"]) ∧
    (a + s = t → a = s → 2*a = t) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w s t n : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 20).take 5 = ["דיה", "שתטול", "כאחד", "מן", "הבנים"]) ∧
    (w = s → t = n*s + w → t = (n+1)*s) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2
  rw [h2, h1, Nat.succ_mul]

end Talmud.AaronHalfShare
