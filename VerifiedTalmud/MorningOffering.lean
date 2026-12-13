import VerifiedTalmud.Catalog
/-! 4:1:6. OBJECTION Restrict to the two morning attempts. The question of work in the morning is left distinct from validity of the offering. -/
namespace Talmud.MorningOffering
open Catalog

inductive Offering where | passover | burnt deriving DecidableEq
abbrev barredEarly (p : Person) (o : Offering) :=
  (p = «rabbi-abahu» ∧ o = .passover) ∨ (p = «rabbi-yose-b-zevida» ∧ o = .passover)
def delayed (o : Offering) := o = .passover ∨ o = .burnt

theorem distinction (o : Offering) :
    (delayed o ∧ ¬barredEarly «rabbi-yose-b-zevida» o) ↔ o = .burnt := by
  unfold delayed; cases o <;> decide

theorem noTransfer :
    ¬∀ o, delayed o → (barredEarly «rabbi-yose-b-zevida» o ↔ barredEarly «rabbi-abahu» .passover) := by
  intro f
  have h := (f .burnt (.inr rfl)).mpr (by decide)
  revert h; decide

end Talmud.MorningOffering
