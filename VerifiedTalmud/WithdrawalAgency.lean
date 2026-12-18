import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.CaravanWithdrawal
import VerifiedTalmud.Catalog

namespace Talmud.WithdrawalAgency
open Catalog
set_option autoImplicit false

def acting (p : Person) (r t : Nat) := p=«rav-nachman-b-yaakov» ∧ t<r

def attribution10 : List String := ["והאמר", "רב", "פועל", "יכול", "לחזור", "בו", "אפי'", "בחצי", "היום"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution10.drop 0).take 2 = ["והאמר", "רב"]) else
  false

theorem before (r t k : Nat) (x : acting «rav-nachman-b-yaakov» r t) : (participant «rav» = true) ∧
    (acting «rav-nachman-b-yaakov» r (t+k) ↔ k<r-t) := by
  refine ⟨by decide, ?_⟩
  unfold acting at *
  grind

theorem caravan (r t : Nat) (h : r≠t) : (participant «rav» = true) ∧
    (¬acting «rav-nachman-b-yaakov» r t ↔ CaravanWithdrawal.own «rava» r t True) := by
  refine ⟨by decide, ?_⟩
  unfold acting CaravanWithdrawal.own
  grind

end Talmud.WithdrawalAgency
