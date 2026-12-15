import VerifiedTalmud.Catalog
/-! 49a:4–6. Restrict to the listed events. False denotes the oath route and true denotes payment. Group injury, capture and death together and compare them with loss and theft. The renter and paid custodian coincide on both classes. -/
namespace Talmud.FourKeepersAndThreeLiabilityProfiles
open Catalog

def paragraph4 : List String := ["מתני׳", "ארבעה", "שומרין", "הן", "שומר", "חנם", "והשואל", "נושא", "שכר", "והשוכר"]
def paragraph5 : List String := ["שומר", "חנם", "נשבע", "על", "הכל", "והשואל", "משלם", "את", "הכל"]
def paragraph6 : List String := ["נושא", "שכר", "והשוכר", "נשבעין", "על", "השבורה", "ועל", "השבויה", "ועל", "המתה", "ומשלמין", "את", "האבדה", "ואת", "הגניבה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev payment (borrower paid renter theftOrLoss : Bool) := borrower || ((paid || renter) && theftOrLoss)

theorem textualCase (e : Bool) :
    ((words.drop 10).take 9 = ["שומר", "חנם", "נשבע", "על", "הכל", "והשואל", "משלם", "את", "הכל"]) ∧
    (payment false false false e = false ∧ payment true false false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 19).take 15 = ["נושא", "שכר", "והשוכר", "נשבעין", "על", "השבורה", "ועל", "השבויה", "ועל", "המתה", "ומשלמין", "את", "האבדה", "ואת", "הגניבה"]) ∧
    (payment false true false e = payment false false true e ∧ payment false true false e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.FourKeepersAndThreeLiabilityProfiles
