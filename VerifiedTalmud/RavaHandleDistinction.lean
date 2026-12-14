import VerifiedTalmud.Catalog
/-! 128a:7–8. Rava distinguishes transmission of impurity from preparation for susceptibility. Assume direct contact suffices and hold all other conditions fixed. Compare direct contact with contact through the handle for the same purpose. -/
namespace Talmud.RavaHandleDistinction
open Catalog

def paragraph7 : List String := ["רבא", "אמר", "ביש", "יד", "לטומאה", "ואין", "יד", "להכשר", "קמיפלגי"]
def paragraph8 : List String := ["מר", "סבר", "יש", "יד", "לטומאה", "ואין", "יד", "להכשר", "ומר", "סבר", "יש", "יד", "לטומאה", "ולהכשר"]

def words : List String := paragraph7 ++ paragraph8
abbrev reaches (both preparation handle : Bool) := !handle || !preparation || both

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (p h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 6 = ["יש", "יד", "לטומאה", "ואין", "יד", "להכשר"] ∧
     (words.drop 19).take 4 = ["יש", "יד", "לטומאה", "ולהכשר"]) ∧
    (reaches true p h ≠ reaches false p h ↔ p = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases h <;> decide

theorem consequence (both p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 9 = ["רבא", "אמר", "ביש", "יד", "לטומאה", "ואין", "יד", "להכשר", "קמיפלגי"]) ∧
    (reaches both p false ≠ reaches both p true ↔ both = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases both <;> cases p <;> decide

end Talmud.RavaHandleDistinction
