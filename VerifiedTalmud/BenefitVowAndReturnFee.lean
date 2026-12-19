import VerifiedTalmud.Catalog
/-! 107b:17. The cited Mishnah continues at 108a:1 with shekel payment, debt payment and return of lost property. Model just the return fee, without valuing the other services. In a locality charging a return fee the corresponding benefit goes to consecrated funds. Use zero for a place with no customary fee. -/
namespace Talmud.BenefitVowAndReturnFee
open Catalog

def words : List String := ["גמ׳", "תנן", "התם", "המודר", "הנאה", "מחבירו"]

def context108ap1 : List String := ["שוקל", "לו", "את", "שקלו", "ופורע", "את", "חובו", "ומחזיר", "לו", "אבידתו", "ובמקום", "שנוטלין", "שכר", "תפול", "הנאה", "להקדש"]
inductive Service where
  | shekel | debt | returnItem
  deriving DecidableEq
def redirected (s : Service) (customaryFee : Nat) :=
  if s = .returnItem then customaryFee else 0

theorem textualCase (s : Service) (fee : Nat) :
    ((words.drop 1).take 5 = ["תנן", "התם", "המודר", "הנאה", "מחבירו"]) ∧
    ((context108ap1.drop 0).take 16 = ["שוקל", "לו", "את", "שקלו", "ופורע", "את", "חובו", "ומחזיר", "לו", "אבידתו", "ובמקום", "שנוטלין", "שכר", "תפול", "הנאה", "להקדש"] ∧ (0 < redirected s fee ↔ s = .returnItem ∧ 0 < fee)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> simp [redirected]

theorem consequence (fee : Nat) :
    ((words.drop 3).take 3 = ["המודר", "הנאה", "מחבירו"]) ∧
    ((context108ap1.drop 0).take 16 = ["שוקל", "לו", "את", "שקלו", "ופורע", "את", "חובו", "ומחזיר", "לו", "אבידתו", "ובמקום", "שנוטלין", "שכר", "תפול", "הנאה", "להקדש"] ∧ (fee - redirected .returnItem fee = 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [redirected]

end Talmud.BenefitVowAndReturnFee
