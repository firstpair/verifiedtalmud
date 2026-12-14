import VerifiedTalmud.Catalog
/-! 35a:8. Rav Yehuda prayed only once every thirty days, busy with study; prayer at such intervals counts as prayer “from time to time”, which may be arranged first. A gap of one day is the ordinary case. From thirty days to thirty days, as Rav Yehuda prayed; any longer gap also counts. -/
namespace Talmud.PrayingOnceInThirtyDays
open Catalog

def words : List String := ["איני", "והא", "רב", "יהודה", "מסדר", "צלותיה", "ומצלי", "שאני", "רב", "יהודה", "כיון", "דמתלתין", "יומין", "לתלתין", "יומין", "הוה", "מצלי", "כפרקים", "דמי"]

abbrev intermittent (gapDays : Nat) : Bool := decide (30 ≤ gapDays)
abbrev mayArrangeFirst (gapDays : Nat) : Bool := intermittent gapDays
abbrev gapOf (p : Person) : Nat := if p = «rav-yehudah-b-yechezkel» then 30 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 3 = ["רב", "יהודה", "מסדר"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 1).take 6 = ["והא", "רב", "יהודה", "מסדר", "צלותיה", "ומצלי"]) ∧
    (mayArrangeFirst (gapOf «rav-yehudah-b-yechezkel») = true ∧ mayArrangeFirst 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 10).take 9 = ["כיון", "דמתלתין", "יומין", "לתלתין", "יומין", "הוה", "מצלי", "כפרקים", "דמי"]) ∧
    (30 ≤ g → intermittent g = true) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp only [intermittent, decide_eq_true_eq]
  omega

end Talmud.PrayingOnceInThirtyDays
