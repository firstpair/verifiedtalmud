import VerifiedTalmud.Catalog
/-! 136a:20. Take death within thirty days as a supplied predicate. The second flag means subsequent betrothal while the status was unresolved. The paragraph ends with the attribution to Rava. Preserve the unnumbered transmitter and leave the ruling open. -/
namespace Talmud.TheWidowsBetrothalWithinTheQuestion
open Catalog

def words : List String := ["איתמר", "מת", "בתוך", "שלשים", "ועמדה", "ונתקדשה", "אמר", "רבינא", "משמיה", "דרבא"]

abbrev caseGiven (earlyDeath betrothed : Bool) := earlyDeath && betrothed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 1 = ["דרבא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 5 = ["מת", "בתוך", "שלשים", "ועמדה", "ונתקדשה"]) ∧
    (caseGiven true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 6).take 4 = ["אמר", "רבינא", "משמיה", "דרבא"]) ∧
    ((words.reverse.take 3).reverse = ["רבינא", "משמיה", "דרבא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheWidowsBetrothalWithinTheQuestion
