import VerifiedTalmud.Catalog
/-! 6b:14. True denotes inadvertence. Isolate the two error requirements for the offering. Use the aligned explanation for both mixed cases. Compare priest and community only on the double error condition. -/
namespace Talmud.MixedIntentOfTheAnointedPriest
open Catalog

def words : List String := ["מזיד", "ועשה", "שוגג", "כו':", "מנא", "ה\"מ", "דתנו", "רבנן", "(ויקרא", "ד,", "ג)", "לאשמת", "העם", "הרי", "משיח", "כצבור", "(שיכול)", "והלא", "דין", "הוא"]

abbrev doubleError (ruling act : Bool) := ruling && act

theorem textualCase (a : Bool) :
    ((words.drop 0).take 4 = ["מזיד", "ועשה", "שוגג", "כו':"]) ∧
    (doubleError false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r a : Bool) :
    ((words.drop 13).take 3 = ["הרי", "משיח", "כצבור"]) ∧
    (doubleError r a = doubleError a r ∧ (r ≠ a → doubleError r a = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

end Talmud.MixedIntentOfTheAnointedPriest
