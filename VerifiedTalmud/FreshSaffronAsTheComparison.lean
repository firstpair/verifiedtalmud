import VerifiedTalmud.Catalog
/-! 20a:17. The mishna fixes the bright part of the crocus and the teaching specifies the moist state. This selects the reference sample only. Drying disqualifies the sample as a standard even when the same part of the flower is retained. -/
namespace Talmud.FreshSaffronAsTheComparison
open Catalog

def words : List String := ["וכקרן", "כרכום", "תנא", "לח", "ולא", "יבש"]

abbrev reference756 (bright moist : Bool) := bright && moist

theorem textualCase (b m : Bool) :
    ((words.drop 0).take 6 = ["וכקרן", "כרכום", "תנא", "לח", "ולא", "יבש"]) ∧
    (reference756 b m = true ↔ b = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases m <;> decide

theorem consequence (b : Bool) :
    ((words.drop 3).take 3 = ["לח", "ולא", "יבש"]) ∧
    (reference756 b false = false ∧ (reference756 b true ≠ reference756 b false ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FreshSaffronAsTheComparison
