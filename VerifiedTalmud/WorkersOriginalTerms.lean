import VerifiedTalmud.Catalog

namespace Talmud.WorkersOriginalTerms
open Catalog

/- SOURCE: Bava Metzia 77a:6–7.
MODELING: Use four dinars per sela. The reported partial payment, completed price and revalued portion are monetary amounts. Exclude unpriced hospitality. -/

def contract (partialPay : Nat) (completion : Nat) (newQuote : Nat) := partialPay=4 ∧ completion=8 ∧ newQuote=6

theorem noRepricing (partialPay : Nat) (completion : Nat) (newQuote : Nat) : contract partialPay completion newQuote → 2*newQuote=completion+partialPay := by
  unfold contract at *
  grind

theorem balancedPremium (partialPay : Nat) (completion : Nat) (newQuote : Nat) : contract partialPay completion newQuote → newQuote-partialPay=completion-newQuote ∧ 0<newQuote-partialPay := by
  unfold contract at *
  grind

end Talmud.WorkersOriginalTerms
