import VerifiedTalmud.Catalog
import VerifiedTalmud.NaziriteLoaves
/-! 78a:12. Apply the exclusion explained at 78a:13–15 to the three unleavened types. The two portions here are categories of bread. Assume equal allocations per type. Compare totals in the same units before and after omitting the poached type. -/
namespace Talmud.TheNaziritesTwoKindsOfMatza
open Catalog

def words : List String := ["נזירות", "היתה", "באה", "שתי", "ידות", "כמצה", "שבתודה:"]

inductive Bread where | loaf | wafer | poached deriving DecidableEq
abbrev selection1684 (k : Bread) := Talmud.NaziriteLoaves.brought (decide (k ≠ .poached)) (decide (k = .poached))

theorem textualCase  :
    ((words.drop 0).take 7 = ["נזירות", "היתה", "באה", "שתי", "ידות", "כמצה", "שבתודה:"]) ∧
    ([Bread.loaf,.wafer,.poached].filter selection1684 = [.loaf,.wafer]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    ((words.drop 3).take 4 = ["שתי", "ידות", "כמצה", "שבתודה:"]) ∧
    (a = b → b = c → 3*(a+b) = 2*(a+b+c)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheNaziritesTwoKindsOfMatza
