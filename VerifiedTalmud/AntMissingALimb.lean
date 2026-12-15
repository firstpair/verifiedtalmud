import VerifiedTalmud.Catalog
/-! 51b:11. Assume the missing limb defeats the measure but leaves creature status. Compare the proposed criteria without deciding between them. Treat the measure and creature status as independent inputs to the two readings. -/
namespace Talmud.AntMissingALimb
open Catalog

def words : List String := ["בעי", "רבא", "נמלה", "שחסרה", "מהו", "שיעורא", "גמירין", "לה", "והא", "חסר", "או", "בריה", "גמירי", "לה", "והאיכא"]

abbrev counts (bySize intact creature : Bool) := if bySize then intact else creature

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["בעי", "רבא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 3 = ["נמלה", "שחסרה", "מהו"] ∧
     (words.drop 5).take 5 = ["שיעורא", "גמירין", "לה", "והא", "חסר"] ∧
     (words.drop 11).take 4 = ["בריה", "גמירי", "לה", "והאיכא"]) ∧
    (counts b false true = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (m c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 3 = ["שיעורא", "גמירין", "לה"] ∧
     (words.drop 10).take 4 = ["או", "בריה", "גמירי", "לה"]) ∧
    (counts true m c ≠ counts false m c ↔ m ≠ c) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

end Talmud.AntMissingALimb
