import VerifiedTalmud.Catalog
/-! 2b:13–14. Limit the comparison to defilement of the sanctuary or its sacred foods. The aligned explanation assigns a fixed goat to Eliezer’s king. Distinguish exemption from a fixed goat even though both fall outside the sliding-scale outcome. -/
namespace Talmud.TheTallyAndEliezersRoyalGoat
open Catalog

def paragraph13 : List String := ["תו", "הא", "דתנן", "ה'", "מביאין", "קרבן", "עולה", "ויורד", "מניינא", "למה", "לי"]
def paragraph14 : List String := ["משום", "דקתני", "סיפא", "נשיא", "כיוצא", "בהן", "ה'", "לאפוקי", "מדר\"א", "דאמר", "נשיא", "מביא", "שעיר"]

def words : List String := paragraph13 ++ paragraph14
abbrev dissenter := «rabbi-eliezer-b-hyrcanus»
inductive Payment where | exempt | sliding | goat deriving DecidableEq
abbrev ruling (royal eliezer : Bool) := if royal then (if eliezer then Payment.goat else .exempt) else .sliding

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 19).take 1 = ["מדר\"א"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 3 = ["נשיא", "כיוצא", "בהן"] ∧
     (words.drop 18).take 6 = ["לאפוקי", "מדר\"א", "דאמר", "נשיא", "מביא", "שעיר"]) ∧
    (dissenter = «rabbi-eliezer-b-hyrcanus» ∧ (ruling r false ≠ ruling r true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 4 = ["מביאין", "קרבן", "עולה", "ויורד"] ∧
     (words.drop 21).take 3 = ["נשיא", "מביא", "שעיר"]) ∧
    (ruling true e ≠ .sliding ∧ ruling false e = .sliding) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheTallyAndEliezersRoyalGoat
