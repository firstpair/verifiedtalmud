import VerifiedTalmud.Catalog
/-! 93a:15–16. Guardians: 1 unpaid, 2 borrower, 3 paid, 4 renter. Losses: 1 lost, 2 stolen, 3 broken, 4 captured, 5 died. The unpaid guardian swears and pays nothing; the borrower pays for everything. They swear for the broken, the captured and the dead animal, and pay for loss and theft. -/
namespace Talmud.FourGuardiansAndTheirOaths
open Catalog

def paragraph15 : List String := ["מתני׳", "ארבעה", "שומרים", "הן", "שומר", "חנם", "והשואל", "נושא", "שכר", "והשוכר", "שומר", "חנם", "נשבע", "על", "הכל", "והשואל", "משלם", "את", "הכל"]
def paragraph16 : List String := ["ונושא", "שכר", "והשוכר", "נשבעים", "על", "השבורה", "ועל", "השבויה", "ועל", "המתה", "ומשלמין", "את", "האבידה", "ואת", "הגניבה:"]

def words : List String := paragraph15 ++ paragraph16
abbrev pays (guardian loss : Nat) : Bool := guardian == 2 || (guardian ≥ 3 && loss ≤ 2)

theorem textualCase  :
    ((words.drop 10).take 9 = ["שומר", "חנם", "נשבע", "על", "הכל", "והשואל", "משלם", "את", "הכל"]) ∧
    ((∀ l, l ≤ 5 → pays 1 l = false) ∧ (∀ l, l ≤ 5 → pays 2 l = true)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, by decide⟩

theorem consequence  :
    ((words.drop 29).take 4 = ["ומשלמין", "את", "האבידה", "ואת"]) ∧
    (pays 3 1 = true ∧ pays 4 2 = true ∧ pays 3 3 = false ∧ pays 4 4 = false ∧ pays 3 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourGuardiansAndTheirOaths
