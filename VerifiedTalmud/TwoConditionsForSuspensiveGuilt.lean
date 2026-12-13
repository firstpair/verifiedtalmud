import VerifiedTalmud.Catalog
/-! 25b:4. Rava explains the Sages’ restriction on the provisional guilt offering. The stated necessary test requires both karet for deliberate violation and a sin offering for inadvertent violation. Dropping the inadvertent-offense requirement would widen the test exactly to cases that incur karet deliberately but lack the corresponding sin offering. The lemma concerns the test alone. -/
namespace Talmud.TwoConditionsForSuspensiveGuilt
open Catalog

def words : List String := ["אמר", "רבא", "מ\"ט", "דרבנן", "דאמרי", "אין", "מביאין", "אשם", "תלוי", "אלא", "על", "דבר", "שזדונו", "כרת", "ושגגתו", "חטאת", "ילפי", "מצות", "מצות", "מחטאת", "חלב"]

def passes (karet sinOffering : Bool) := karet && sinOffering

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (k s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 11 = ["אין", "מביאין", "אשם", "תלוי", "אלא", "על", "דבר", "שזדונו", "כרת", "ושגגתו", "חטאת"]) ∧
    (passes k s = false ↔ k = false ∨ s = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

theorem consequence (k s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 4 = ["שזדונו", "כרת", "ושגגתו", "חטאת"] ∧
     (words.drop 16).take 5 = ["ילפי", "מצות", "מצות", "מחטאת", "חלב"]) ∧
    (passes k s ≠ k ↔ k = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

end Talmud.TwoConditionsForSuspensiveGuilt
