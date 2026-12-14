import VerifiedTalmud.Catalog
/-! 45b:5. Let k be an olive bulk and x a smaller amount in the same unit. A true flag marks dough at the place of kneading. Both teachings are assigned to Rabbi Shimon ben Elazar. -/
namespace Talmud.KneadingPlaceDistinction
open Catalog

def words : List String := ["אמר", "ליה", "אביי", "תרצת", "בכזית", "פחות", "מכזית", "מי", "תרצת", "אלא", "הא", "והא", "ר'", "שמעון", "בן", "אלעזר", "היא", "ולא", "קשיא", "הא", "במקום", "לישה", "הא", "שלא", "במקום", "לישה"]

abbrev mustRemove (kneading : Bool) := kneading

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 13).take 3 = ["שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (x k : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 3).take 6 = ["תרצת", "בכזית", "פחות", "מכזית", "מי", "תרצת"]) ∧
    (x < k → ¬ k ≤ x) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 19).take 7 = ["הא", "במקום", "לישה", "הא", "שלא", "במקום", "לישה"]) ∧
    (mustRemove a ≠ mustRemove b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.KneadingPlaceDistinction
