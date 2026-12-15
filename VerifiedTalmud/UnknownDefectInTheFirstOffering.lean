import VerifiedTalmud.Catalog
/-! 64a:14. Assume the first was believed valid but actually disqualified. Under the intention test the second act was intended as unnecessary. The question remains unresolved. Compare the actor’s belief with the actual fitness of the first offering. -/
namespace Talmud.UnknownDefectInTheFirstOffering
open Catalog

def words : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "נמצאת", "הראשונה", "כחושה", "בבני", "מעיין", "מהו", "בתר", "מחשבתו", "אזלינן", "וגברא", "לאיסורא", "קא", "מיכוין", "או", "דלמא", "בתר", "מעשיו", "אזלינן"]

abbrev liable (byIntent believedValid actuallyValid : Bool) := if byIntent then believedValid else actuallyValid

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 5).take 6 = ["נמצאת", "הראשונה", "כחושה", "בבני", "מעיין", "מהו"] ∧
     (words.drop 11).take 3 = ["בתר", "מחשבתו", "אזלינן"] ∧
     (words.drop 18).take 5 = ["או", "דלמא", "בתר", "מעשיו", "אזלינן"]) ∧
    (liable i true false = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (b a : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 11).take 3 = ["בתר", "מחשבתו", "אזלינן"] ∧
     (words.drop 20).take 3 = ["בתר", "מעשיו", "אזלינן"]) ∧
    (liable true b a ≠ liable false b a ↔ b ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

end Talmud.UnknownDefectInTheFirstOffering
