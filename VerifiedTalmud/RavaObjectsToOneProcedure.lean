import VerifiedTalmud.Catalog
/-! 16a:5. Rava reads the requirement as all the procedures. Two flags illustrate the difference between all and any, without counting the actual procedures. He proposes that one procedure suffices. With two modeled procedures the readings differ exactly when one alone is performed. -/
namespace Talmud.RavaObjectsToOneProcedure
open Catalog

def words : List String := ["איתיביה", "רבא", "לרב", "נחמן", "כל", "שלא", "נעשית", "בכל", "אלו", "תני", "באחת", "מכל", "אלו"]

abbrev allDone (a b : Bool) := a && b
abbrev anyDone (a b : Bool) := a || b

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["לרב", "נחמן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 9 = ["איתיביה", "רבא", "לרב", "נחמן", "כל", "שלא", "נעשית", "בכל", "אלו"]) ∧
    (allDone a b = true → anyDone a b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 9).take 4 = ["תני", "באחת", "מכל", "אלו"]) ∧
    (allDone a b ≠ anyDone a b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RavaObjectsToOneProcedure
