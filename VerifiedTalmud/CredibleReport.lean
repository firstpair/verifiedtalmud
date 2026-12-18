import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CredibleReport
open Catalog
set_option autoImplicit false

/-! Rav Ashi proposes support for Rav, Rav Sheizvi an objection.
These are roles in the argument, not settled opinions about credibility. -/
inductive Case where | delivery | inspection | unspecified | specified
  deriving DecidableEq
def cited : Person → Case → Prop
  | p, .delivery => p = «rav»
  | p, .inspection => p = «rav-ashi»
  | p, .unspecified => p = «rav-sheizvi»
  | _, .specified => False

def byExposure (c : Case) := c ≠ .unspecified
def byOtherCause (c : Case) := c = .inspection ∨ c = .specified

def attribution18 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "רב", "נאמן", "הכהן", "לומר", "בכור", "זה", "נתן", "לי", "ישראל", "במומו", "מאי", "טעמא", "כל", "מילתא", "דעבידא", "לאיגלויי", "לא", "משקרי", "בה", "אינשי", "אמר", "רב", "אשי", "אף", "אנן", "נמי", "תנינא", "נאמן", "הכהן", "לומר", "הראיתי", "בכור", "זה", "ובעל", "מום", "הוא", "מאי", "טעמא", "לאו", "משום", "דאמרינן", "מילתא", "דעבידא", "לאיגלויי", "לא", "משקרי", "בה", "אינשי"]
def attribution20 : List String := ["מתיב", "רב", "שיזבי", "האומר", "למי", "שאין", "נאמן", "על", "המעשר", "קח", "לי", "ממי", "שהוא", "נאמן", "או", "ממי", "שהוא", "מעשר", "אינו", "נאמן", "אמאי", "נימא", "כל", "מילתא", "דעבידא", "לאיגלויי", "לא", "משקרי", "בה", "אינשי"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution18.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution18.drop 4).take 3 = ["אמר", "רב", "נאמן"]) else
  if p = «rav-ashi» then decide ((attribution18.drop 26).take 2 = ["רב", "אשי"]) else
  if p = «rav-sheizvi» then decide ((attribution20.drop 1).take 2 = ["רב", "שיזבי"]) else
  false

theorem difference (c : Case) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rav-ashi» = true ∧
     participant «rav-sheizvi» = true) ∧
    ((byExposure c ∧ ¬byOtherCause c) ↔ cited «rav» c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> simp [cited,byExposure,byOtherCause] <;> decide

theorem shared_predictions (p : Person) (c : Case)
    (h : cited p c) (k : p ≠ «rav») : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rav-ashi» = true ∧
     participant «rav-sheizvi» = true) ∧
    (byExposure c ↔ byOtherCause c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> simp_all [cited,byExposure,byOtherCause]

theorem no_forcing :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rav-ashi» = true ∧
     participant «rav-sheizvi» = true) ∧
    (∃ accept : Case → Prop,
      (∀ c, cited «rav-ashi» c → accept c) ∧
      (∀ c, cited «rav-sheizvi» c → ¬accept c) ∧ accept .specified ∧
      ¬accept .delivery) := by
  refine ⟨by decide, ?_⟩
  refine ⟨byOtherCause,?_,?_,Or.inr rfl,by simp [byOtherCause]⟩ <;>
    intro c <;> cases c <;> simp [cited,byOtherCause] <;> decide

theorem exact_test (c : Case) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rav-ashi» = true ∧
     participant «rav-sheizvi» = true) ∧
    ((byExposure c ↔ byOtherCause c) ↔ c ≠ .delivery) := by
  refine ⟨by decide, ?_⟩
  cases c <;> simp [byExposure,byOtherCause]

end Talmud.CredibleReport
