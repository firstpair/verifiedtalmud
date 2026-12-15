import VerifiedTalmud.Catalog
/-! 59a:19. Model the distinction introduced here using the explanation on 59b. Compare the usual sin offering first with the burnt offering already brought. Test acceptance after the fact, leaving the preferred sequence unchanged. -/
namespace Talmud.TheExceptionalBurntOfferingOrder
open Catalog

def words : List String := ["אמר", "רבא", "שאני", "עולת", "מצורע", "דרחמנא", "אמר"]

abbrev orderAccepted (exception burntFirst : Bool) := !burntFirst || exception

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["אמר", "רבא", "שאני", "עולת", "מצורע"]) ∧
    (orderAccepted true b ≠ orderAccepted false b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 5 = ["שאני", "עולת", "מצורע", "דרחמנא", "אמר"]) ∧
    (orderAccepted e false = true ∧ orderAccepted e true = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheExceptionalBurntOfferingOrder
