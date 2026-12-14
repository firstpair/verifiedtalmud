import VerifiedTalmud.Catalog
/-! 85a:23. The flags mark a payment for damage and one for pain; the result counts the payments. All the others are paid in addition to damages. “A wound for a wound” adds pain where there is damage, so at least the damage payment is due and pain adds to it. -/
namespace Talmud.PainPaidAlongsideDamage
open Catalog

def words : List String := ["תנא", "וכולן", "משתלמין", "במקום", "נזק", "מנהני", "מילי", "אמר", "רב", "זביד", "משמיה", "דרבא", "אמר", "קרא", "(שמות", "כא,", "כה)", "פצע", "תחת", "פצע", "ליתן", "צער", "במקום", "נזק"]

abbrev payments (damage pain : Bool) : Nat := (if damage then 1 else 0) + (if pain then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 8).take 2 = ["רב", "זביד"]) else
  if p = «rava» then decide ((words.drop 11).take 1 = ["דרבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     (words.drop 1).take 4 = ["וכולן", "משתלמין", "במקום", "נזק"]) ∧
    (payments true true = 2 ∧ payments true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 7 = ["פצע", "תחת", "פצע", "ליתן", "צער", "במקום", "נזק"]) ∧
    (payments true p ≥ 1 ∧ payments true true = payments true false + 1) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PainPaidAlongsideDamage
