import VerifiedTalmud.Catalog
/-! 84a:1. A true flag means the sale was made on condition that there be no such claim. The question sets Rav’s ruling here against the view that such a condition stands. With the waiver he still allows the claim. -/
namespace Talmud.OverreachWaiverDispute
open Catalog

def words : List String := ["וסבר", "רב", "תנאו", "קיים", "והא", "איתמר", "האומר", "לחבירו", "על", "מנת", "שאין", "לך", "עלי", "אונאה", "רב", "אמר", "יש", "לו", "עליו", "אונאה", "ושמואל", "אמר", "אין", "לו", "עליו", "אונאה"]

abbrev ravClaim (_waived : Bool) := true
abbrev shmuelClaim (waived : Bool) := !waived

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["וסבר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 20).take 1 = ["ושמואל"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 12 = ["רב", "אמר", "יש", "לו", "עליו", "אונאה", "ושמואל", "אמר", "אין", "לו", "עליו", "אונאה"]) ∧
    (ravClaim w ≠ shmuelClaim w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["וסבר", "רב", "תנאו", "קיים"]) ∧
    (ravClaim true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OverreachWaiverDispute
