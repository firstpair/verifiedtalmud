import VerifiedTalmud.Catalog
/-! 20a:13. The baraita includes the frankincense because it comes with the handful in one vessel; the flags mark the handful and the frankincense, each requiring salt. The earlier principle already covers whatever needs other items brought for it, as wood is brought for the handful; the first flag marks that principle, the second the shared vessel, either suffices. -/
namespace Talmud.SaltForTheFrankincenseToo
open Catalog

def words : List String := ["אמר", "מר", "אין", "לי", "אלא", "קומץ", "(מנחה)", "מנין", "לרבות", "את", "הלבונה", "מרבה", "אני", "את", "הלבונה", "שכן", "באה", "עמה", "בכלי", "אחד", "והא", "אמרת", "מה", "מנחה", "מיוחדת", "שאחרים", "באין", "חובה", "לה"]

abbrev salted (handful frankincense : Bool) : Bool := handful || frankincense
abbrev needsSalt (requiresOthers : Bool) (comesInVessel : Bool) : Bool := requiresOthers || comesInVessel

theorem textualCase (h f : Bool) :
    ((words.drop 11).take 9 = ["מרבה", "אני", "את", "הלבונה", "שכן", "באה", "עמה", "בכלי", "אחד"]) ∧
    (salted true f = true ∧ salted h true = true ∧ salted false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

theorem consequence (r v : Bool) :
    ((words.drop 22).take 7 = ["מה", "מנחה", "מיוחדת", "שאחרים", "באין", "חובה", "לה"]) ∧
    (needsSalt true v = true ∧ needsSalt r true = true ∧ needsSalt false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases v <;> decide

end Talmud.SaltForTheFrankincenseToo
