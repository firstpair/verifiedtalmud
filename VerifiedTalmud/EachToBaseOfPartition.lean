import VerifiedTalmud.Catalog
/-! 94a:1. To base. To base. -/
namespace Talmud.EachToBaseOfPartition
open Catalog

def words : List String := ["זה", "מטלטל", "עד", "עיקר", "מחיצה", "וזה", "מטלטל", "עד", "עיקר", "מחיצה"]

abbrev each5606 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["זה", "מטלטל", "עד", "עיקר", "מחיצה"]) ∧
    (each5606 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["וזה", "מטלטל", "עד", "עיקר", "מחיצה"]) ∧
    (each5606 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EachToBaseOfPartition
