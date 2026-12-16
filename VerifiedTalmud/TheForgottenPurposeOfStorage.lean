import VerifiedTalmud.Catalog
/-! 91a:1. Abaye sets up the case at the end of 90b. With no new purpose, retain the original assignment. Explicit cancellation is outside this case. Assume the carrying conditions of the mishna. For a positive amount below the ordinary measure, liability now depends exactly on the earlier special purpose. -/
namespace Talmud.TheForgottenPurposeOfStorage
open Catalog

def words : List String := ["מהו", "דתימא", "בטולי", "בטלה", "מחשבתו", "קמ\"ל", "כל", "העושה", "על", "דעת", "ראשונה", "הוא", "עושה"]

abbrev intent863 (prior : Bool) (current : Option Bool) := current.getD prior
abbrev liable863 (prior : Bool) (amount ordinary : Nat) := 0 < amount ∧ (intent863 prior none = true ∨ ordinary ≤ amount)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["מהו", "דתימא"]) else
  false

theorem textualCase (prior : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 5 = ["מהו", "דתימא", "בטולי", "בטלה", "מחשבתו"]) ∧
    (intent863 prior none = prior) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (prior : Bool) (n ordinary : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 7 = ["כל", "העושה", "על", "דעת", "ראשונה", "הוא", "עושה"]) ∧
    (0 < n → n < ordinary → (liable863 prior n ordinary ↔ prior = true)) := by
  refine ⟨by decide, ?_⟩
  intro hn hlt
  simp [liable863, intent863, hn, Nat.not_le_of_lt hlt]

end Talmud.TheForgottenPurposeOfStorage
