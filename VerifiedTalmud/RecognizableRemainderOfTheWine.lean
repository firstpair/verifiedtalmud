import VerifiedTalmud.Catalog
/-! 37b:15. Restrict the test to this proposed designation of wine. Treat recognition as a separate necessary condition. Compare the two tests without assigning a general view on retroactivity to Rava. -/
namespace Talmud.RecognizableRemainderOfTheWine
open Catalog

def words : List String := ["רבא", "אמר", "שאני", "התם", "דבעינן", "ראשית", "ששיריה", "ניכרין"]

abbrev passes (retroactive identifiable : Bool) := retroactive && identifiable

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["רבא", "אמר", "שאני", "התם", "דבעינן", "ראשית", "ששיריה", "ניכרין"]) ∧
    (passes r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 3 = ["ראשית", "ששיריה", "ניכרין"]) ∧
    (passes r i ≠ r ↔ r = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> decide

end Talmud.RecognizableRemainderOfTheWine
