import VerifiedTalmud.Catalog
/-! 85a:20. Record the injured party’s stated basis for refusal as distrust of the person responsible. The second objection challenges the value of unpaid care. This models the dialogue about compensation only. -/
namespace Talmud.TwoObjectionsToProposedMedicalCompensation
open Catalog

def words : List String := ["ואי", "א\"ל", "אסייך", "אנא", "א\"ל", "דמית", "עלי", "כאריא", "ארבא", "ואי", "א\"ל", "מייתינא", "אסיא", "דמגן", "במגן", "א\"ל", "אסיא", "דמגן", "במגן", "מגן", "שוה"]

inductive Offer where | personal | unpaid deriving DecidableEq
inductive Objection where | distrust | value deriving DecidableEq
abbrev reply (o : Offer) := if o == .personal then Objection.distrust else .value

theorem textualCase (o : Offer) :
    ((words.drop 2).take 2 = ["אסייך", "אנא"] ∧
     (words.drop 5).take 4 = ["דמית", "עלי", "כאריא", "ארבא"]) ∧
    (reply o = .distrust ↔ o = .personal) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a b : Offer) :
    ((words.drop 11).take 4 = ["מייתינא", "אסיא", "דמגן", "במגן"] ∧
     (words.drop 16).take 5 = ["אסיא", "דמגן", "במגן", "מגן", "שוה"]) ∧
    (reply a = reply b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoObjectionsToProposedMedicalCompensation
