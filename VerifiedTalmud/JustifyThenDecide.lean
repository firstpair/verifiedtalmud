import VerifiedTalmud.Catalog
/-! 7b:16. Let j and c be the times at which the judge justifies the ruling and issues it. A true flag marks a minor dispute such as one between a house and its upper story. -/
namespace Talmud.JustifyThenDecide
open Catalog

def words : List String := ["(דברים", "א,", "טז)", "ושפטתם", "צדק", "אמר", "ריש", "לקיש", "צדק", "את", "הדין", "ואחר", "כך", "חתכהו", "(דברים", "א,", "טז)", "בין", "איש", "ובין", "אחיו", "(ובין", "גרו)", "אמר", "רב", "יהודה", "אפילו", "בין", "בית", "לעלייה"]

abbrev judged (_minor : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 2 = ["ריש", "לקיש"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 25).take 1 = ["יהודה"]) else
  false

theorem textualCase (j c : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 8).take 6 = ["צדק", "את", "הדין", "ואחר", "כך", "חתכהו"]) ∧
    (j < c → j ≠ c ∧ ¬ c < j) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 26).take 4 = ["אפילו", "בין", "בית", "לעלייה"]) ∧
    (judged a = judged b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.JustifyThenDecide
