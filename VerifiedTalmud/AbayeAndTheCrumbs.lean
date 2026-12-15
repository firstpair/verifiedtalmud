import VerifiedTalmud.Catalog
/-! 105b:9. Use the two reported explanations as labels for the earlier and later accounts. Both explanations recommend gathering crumbs. No causal claim about poverty is assumed. -/
namespace Talmud.AbayeAndTheCrumbs
open Catalog

def words : List String := ["ואמר", "אביי", "מריש", "הוה", "אמינא", "האי", "דכנשי", "נשווראה", "משום", "מנקירותא", "אמר", "לי", "מר", "משום", "דקשי", "לעניותא"]

inductive Reason where | cleanliness | poverty deriving DecidableEq
abbrev rationale (taught : Bool) := if taught then Reason.poverty else Reason.cleanliness
abbrev collect (_ : Reason) := true

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["ואמר", "אביי"]) else
  false

theorem textualCase (x y : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 8 = ["מריש", "הוה", "אמינא", "האי", "דכנשי", "נשווראה", "משום", "מנקירותא"] ∧
     (words.drop 10).take 6 = ["אמר", "לי", "מר", "משום", "דקשי", "לעניותא"]) ∧
    (rationale x = rationale y ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 2 = ["דכנשי", "נשווראה"] ∧
     (words.drop 13).take 3 = ["משום", "דקשי", "לעניותא"]) ∧
    (collect (rationale false) = collect (rationale true) ∧ rationale false ≠ rationale true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeAndTheCrumbs
